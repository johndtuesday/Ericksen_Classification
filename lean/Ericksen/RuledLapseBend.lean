import Ericksen.RuledAffineFactors
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- A reading on the coordinate section has zero derivative in the
erased direction wherever the original reading is differentiable. -/
theorem ruling_erased_partial {F : V→ℝ} (i : Fin 3) {y : V}
    (d : DifferentiableAt ℝ F (rulingErase i y)) : pd i (F ∘ rulingErase i) y=0 := by
  unfold pd;rw [fderiv_comp y d (rulingErase i).differentiableAt,(rulingErase i).fderiv,ContinuousLinearMap.comp_apply,ruling_erase_axis,if_pos rfl,map_zero]

/-- Logarithmic differentiation of an individually separated positive
factor makes its clock rate independent of arclength on the full germ. -/
theorem ruling_factor_clock_freeze {A : V→ℝ}
    (reg : ∀ᶠ y in 𝓝 (0:V),0<A y ∧ DifferentiableAt ℝ A y)
    (factor : ∀ᶠ y in 𝓝 (0:V),let B:=rulingErase 1 y;let Z:=rulingErase 0
      A y*A (Z B)=A B*A (Z y)) :
    pd 0 (Real.log ∘ A) =ᶠ[𝓝 (0:V)] pd 0 (Real.log ∘ A) ∘ rulingErase 1 := by
  let B:=rulingErase 1; let Z:=rulingErase 0;let L:=Real.log ∘ A
  have lim (i : Fin 3) : Tendsto (rulingErase i) (𝓝 0) (𝓝 0):=by simpa using (rulingErase i).continuous.tendsto (0:V)
  have data : ∀ᶠ y in 𝓝 (0:V),0<A y ∧ DifferentiableAt ℝ L y:=reg.mono fun y h=>⟨h.1,(Real.hasDerivAt_log h.1.ne').differentiableAt.comp y h.2⟩
  have eq : (fun y=>L y+(L ∘ Z ∘ B) y) =ᶠ[𝓝 (0:V)] fun y=>(L ∘ B) y+(L ∘ Z) y:=by
    filter_upwards [factor,data,(lim 1).eventually data,(lim 0).eventually data,((lim 0).comp (lim 1)).eventually data] with y f h b z zb
    exact (Real.log_mul h.1.ne' zb.1.ne').symm.trans ((congrArg Real.log f).trans (Real.log_mul b.1.ne' z.1.ne'))
  filter_upwards [eq.eventuallyEq_nhds,data,(lim 1).eventually data,(lim 0).eventually data,((lim 0).comp (lim 1)).eventually data] with y h d b z zb
  have db:=b.2.comp y B.differentiableAt;have dz:=z.2.comp y Z.differentiableAt
  have dzb:=zb.2.comp (B y) Z.differentiableAt
  have j:=pd_congr h 0
  have plus {f g : V→ℝ} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
      pd 0 (fun z=>f z+g z) y=pd 0 f y+pd 0 g y:=DFunLike.congr_fun (df.hasFDerivAt.add dg.hasFDerivAt).fderiv _
  change pd 0 (fun w=>L w+((L ∘ rulingErase 0) ∘ rulingErase 1) w) y=pd 0 (fun w=>(L ∘ rulingErase 1) w+(L ∘ rulingErase 0) w) y at j
  rw [plus d.2 (dzb.comp y B.differentiableAt),plus db dz,
    ruling_section_partial (i:=1) (j:=0) (by decide) dzb,ruling_erased_partial 0 zb.2,ruling_erased_partial 0 z.2,
    ruling_section_partial (i:=1) (j:=0) (by decide) b.2,add_zero,add_zero] at j
  exact j

/-- With nonzero signed curvature, Codazzi and arclength independence of
the product Hk give the physical bend from the logarithmic lapse derivative. -/
theorem ruled_lapse_bend {Y D : V→V} {H k b : V→ℝ} {y : V}
    (dy : DifferentiableAt ℝ Y y) (dk : DifferentiableAt ℝ k (Y y)) (dh : DifferentiableAt ℝ H y)
    (hp : 0<H y) (nz : k (Y y)≠0) (vel : pd 1 Y y=D (Y y))
    (cod : fderiv ℝ k (Y y) (D (Y y))= -b (Y y)*k (Y y))
    (flat : pd 1 (fun w=>H w*k (Y w)) y=0) :
    pd 1 (Real.log ∘ H) y=b (Y y) ∧ pd 1 H y=H y*b (Y y) := by
  have p : pd 1 (k ∘ Y) y= -b (Y y)*k (Y y):=by unfold pd;rw [fderiv_comp y dk dy,ContinuousLinearMap.comp_apply];change fderiv ℝ k (Y y) (pd 1 Y y)=_;rwa [vel]
  have jet : pd 1 (fun w=>H w*k (Y w)) y=H y*pd 1 (k ∘ Y) y+k (Y y)*pd 1 H y:=DFunLike.congr_fun (dh.hasFDerivAt.mul (dk.comp y dy).hasFDerivAt).fderiv _
  rw [jet,p] at flat
  have h : pd 1 H y=H y*b (Y y):=by apply mul_right_cancel₀ nz; linarith only [flat]
  refine ⟨?_,h⟩
  rw [ruling_log_partial dh hp.ne',h];field_simp

end
end Ericksen.Repeated
