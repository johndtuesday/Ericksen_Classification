import Ericksen.GlobalShellLongitude

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- The ordinary meridian partial of a scalar in unwrapped spherical coordinates. -/
def shellT (q : ℝ → ℝ → ℝ) (s t : ℝ) := deriv (fun a=>q a t) s

/-- The ordinary longitude partial of an angular scalar. -/
def shellP (q : ℝ → ℝ → ℝ) (s t : ℝ) := deriv (q s) t

/-- Taking either scalar coordinate partial lowers the finite joint
regularity by one on the original open angular germ. -/
theorem shell_partial_regular (q : ℝ → ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ)
    (reg : ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry q) z) :
    ContDiffAt ℝ n (Function.uncurry (shellT q)) z ∧ ContDiffAt ℝ n (Function.uncurry (shellP q)) z := by
  have gr : ContDiffAt ℝ n (fderiv ℝ (Function.uncurry q)) z:=reg.fderiv_right (by norm_cast)
  have loc:=reg.eventually (by norm_num)
  have eq:=loc.mono fun y h=>shell_coordinate_slopes q y (h.differentiableAt (by norm_cast;omega))
  exact ⟨(gr.clm_apply (contDiffAt_const (c:=(1,0)))).congr_of_eventuallyEq (eq.mono fun _ v=>v.1.symm),
    (gr.clm_apply (contDiffAt_const (c:=(0,1)))).congr_of_eventuallyEq (eq.mono fun _ v=>v.2.symm)⟩

/-- The two orders of ordinary angular differentiation agree at a C² point. -/
theorem shell_mixed_commute (q : ℝ → ℝ → ℝ) (s t : ℝ) (reg : ContDiffAt ℝ 2 (Function.uncurry q) (s,t)) :
    shellP (shellT q) s t=shellT (shellP q) s t := by
  obtain ⟨_,_,a,b,_,_⟩:=shell_partial_jets q s t reg
  exact b.deriv.trans a.deriv.symm

/-- At a C³ point, taking the longitude derivative commutes with both
meridional derivatives in the actual shell operator. -/
theorem shell_third_commute (q : ℝ → ℝ → ℝ) (s t : ℝ) (reg : ContDiffAt ℝ 3 (Function.uncurry q) (s,t)) :
    shellP (shellT (shellT q)) s t=shellT (shellT (shellP q)) s t := by
  have tReg:=(shell_partial_regular q 2 (s,t) reg).1
  rw [shell_mixed_commute (shellT q) s t tReg]
  have path : Tendsto (fun a : ℝ=>(a,t)) (𝓝 s) (𝓝 (s,t)):=continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have eq : (fun a=>shellP (shellT q) a t) =ᶠ[𝓝 s] fun a=>shellT (shellP q) a t:=
    (path.eventually (reg.eventually (by norm_num))).mono fun y hy=>shell_mixed_commute q y t (hy.of_le (by decide))
  exact eq.deriv_eq

/-- Differentiating the constant-source shell equation gives the homogeneous
equation for the longitude derivative. C³ on a germ suffices. -/
theorem shell_longitude_equation (q : ℝ → ℝ → ℝ) (s t ω K : ℝ)
    (reg : ContDiffAt ℝ 3 (Function.uncurry q) (s,t)) (law : ∀ᶠ b in 𝓝 t,shellOperator ω q s b=K) :
    shellOperator ω (shellP q) s t=0 := by
  have qr:=shell_partial_regular q 2 (s,t) reg
  have tt:=(shell_partial_regular (shellT q) 1 (s,t) qr.1).1
  have pp:=(shell_partial_regular (shellP q) 1 (s,t) qr.2).2
  have read (g : ℝ → ℝ → ℝ) (dg : DifferentiableAt ℝ (Function.uncurry g) (s,t)) :
      HasDerivAt (g s) (shellP g s t) t:=by
    have curve : HasDerivAt (fun b=>(s,b)) (0,1) t:=(hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact (dg.hasFDerivAt.comp_hasDerivAt t curve).differentiableAt.hasDerivAt
  let a:=Real.cos s/Real.sin s;let b:=(Real.sin s^2)⁻¹+ω^2
  have d:=(((((read _ (tt.differentiableAt le_rfl)).add ((read _ (qr.1.differentiableAt (by decide))).const_mul a)).add
    ((read _ (pp.differentiableAt le_rfl)).const_mul b)).sub ((read _ (qr.2.differentiableAt (by decide))).const_mul (5*ω))).add
    ((read _ (reg.differentiableAt (by decide))).const_mul 6))
  have h:=d.unique ((hasDerivAt_const t K).congr_of_eventuallyEq law)
  rw [shell_third_commute q s t reg,shell_mixed_commute q s t (reg.of_le (by decide))] at h
  exact h

/-- A C³ whole-cover solution supplies a C² homogeneous longitude field
with global finite squared mass and the pointwise O(sin θ) pole bound. -/
theorem shell_longitude_global_data {q : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution q ω K C)
    (nw : ω≠0) (reg : ∀ z∈shellStrip,ContDiffAt ℝ 3 (Function.uncurry q) z) :
    IntegrableOn (fun z : ℝ × ℝ=>Real.sin z.1*(shellP q z.1 z.2)^2) shellStrip ∧
    ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry (shellP q)) z ∧
      shellOperator ω (shellP q) z.1 z.2=0 ∧ |shellP q z.1 z.2|≤C*Real.sin z.1 := by
  refine ⟨shell_longitude_square_integrable h nw,?_⟩
  intro z hz
  exact ⟨(shell_partial_regular q 2 z (reg z hz)).2,
    shell_longitude_equation q z.1 z.2 ω K (reg z hz) (Eventually.of_forall fun t=>(h (z.1,t) ⟨hz.1,mem_univ _⟩).2.1),
    (h z hz).2.2.2.2⟩
end
end Ericksen.Plane.Dilation
