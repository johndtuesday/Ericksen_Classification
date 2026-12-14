import Ericksen.ConstantSliceShears
namespace Ericksen.OneTwist
open Filter Topology Matrix Metric Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A transverse Codazzi identity and its advective transport force
a conserved scalar to be locally constant when the cross derivative
of the shift is nonzero at the mark. The two horizontal labels are explicit. -/
theorem cross_shear_constant {f S : V → ℝ} {z : V} {i j : Fin 3}
    (all : ∀ k : Fin 3,k=0 ∨ k=i ∨ k=j) (sf : ContDiffAt ℝ ∞ f z) (ss : ContDiffAt ℝ ∞ S z)
    (nz : pd j S z≠0) (zero : pd j f =ᶠ[𝓝 z] fun _=>0)
    (tr : pd 0 f =ᶠ[𝓝 z] fun y=>S y*pd i f y) : f =ᶠ[𝓝 z] fun _=>f z := by
  have near : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y ∧ fderiv ℝ f y=0 := by
    filter_upwards [(show ContDiffAt ℝ 2 f z from sf.of_le (by decide)).eventually (by norm_num),
      (show ContDiffAt ℝ 2 S z from ss.of_le (by decide)).eventually (by norm_num),
      (pd_smooth ss j).continuousAt.eventually_ne nz,eventually_eventually_nhds.mpr zero,eventually_eventually_nhds.mpr tr] with y f₂ s₂ nonzero zy ty
    have comm:=leaf_jet_symmetric f₂
    have zz (k : Fin 3) : pd k (pd j f) y=0 := by simpa [pd] using pd_congr zy k
    have di : DifferentiableAt ℝ (pd i f) y:=((f₂.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    have deriv : pd j (fun x=>S x*pd i f x) y=pd j S y*pd i f y+S y*pd j (pd i f) y := by
      unfold pd at *;rw [fderiv_mul (s₂.differentiableAt (by decide)) di];simp;ring
    have eq:=pd_congr ty j
    rw [show pd j (pd 0 f) y=pd 0 (pd j f) y from comm j 0,zz,deriv,
      show pd j (pd i f) y=pd i (pd j f) y from comm j i,zz,mul_zero,add_zero] at eq
    have iz:=(mul_eq_zero.mp eq.symm).resolve_left nonzero
    have van (k : Fin 3) : pd k f y=0 := by
      rcases all k with rfl|rfl|rfl
      · simpa only [iz,mul_zero] using ty.self_of_nhds
      · exact iz
      · exact zy.self_of_nhds
    refine ⟨f₂.differentiableAt (by decide),?_⟩
    ext1 w
    conv_lhs=>rw [←basis_sum w,map_sum]
    simp [map_smul,show ∀ k,fderiv ℝ f y (basisVector k)=0 from van]
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds z pr] with y hy
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun a ha=>(ball ha).1.differentiableWithinAt) (fun a ha=>(ball ha).2) hy (mem_ball_self pr)

/-- The first implication of Appendix D.2. If the mixed lapse Hessian
vanishes throughout a neighborhood, both conserved weights are constant
there after shrinking, provided both cross shears are nonzero at the mark. -/
theorem mixed_zero_freezes_shears {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (ne : d₁≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0)
    (mixed : ∀ᶠ y in 𝓝 F.base.coords,pairLapseHessian u v 1 1 y 0 1=0) :
    let f:=fun y=>Real.exp (-u y-v y)^4*pd 2 P y
    let g:=fun y=>Real.exp (v y)^4*pd 1 Q y
    ∀ᶠ y in 𝓝 F.base.coords,f y=f F.base.coords ∧ g y=g F.base.coords := by
  intro f g
  let z:=F.base.coords
  obtain ⟨su,sv,sp,sq,_,_,_⟩:=law.self_of_nhds
  have fsm : ContDiffAt ℝ ∞ f z:=((su.neg.sub sv).exp.pow 4).mul (pd_smooth sp 2)
  have gsm : ContDiffAt ℝ ∞ g z:=(sv.exp.pow 4).mul (pd_smooth sq 1)
  have equations : ∀ᶠ y in 𝓝 z,pd 2 f y=0 ∧ pd 1 g y=0 ∧ pd 0 f y=P y*pd 1 f y ∧ pd 0 g y=Q y*pd 2 g y := by
    filter_upwards [developed_pair_gauss_codazzi base p₁ p₂ p₃ ne law,developed_pair_evolution base p₁ p₂ p₃ law,mixed] with y c e h
    have ft:=e.2.1;have gt:=e.2.2.1
    rw [h,mul_zero] at ft gt
    have fv:=(mul_eq_zero.mp ft).resolve_left (sub_ne_zero.mpr ne)
    have gv:=(mul_eq_zero.mp gt).resolve_left (sub_ne_zero.mpr ne)
    have fy : pd 2 f y=0:=c.1
    have gx : pd 1 g y=0:=c.2.1
    change pd 0 f y-P y*pd 1 f y-Q y*pd 2 f y=0 at fv
    change pd 0 g y-P y*pd 1 g y-Q y*pd 2 g y=0 at gv
    rw [fy,mul_zero,sub_zero] at fv
    rw [gx,mul_zero,sub_zero] at gv
    exact ⟨fy,gx,sub_eq_zero.mp fv,sub_eq_zero.mp gv⟩
  have fconst:=cross_shear_constant (i:=1) (j:=2) (by intro i;fin_cases i <;> decide) fsm sp p
    (equations.mono fun _ h=>h.1) (equations.mono fun _ h=>h.2.2.1)
  have gconst:=transported_shear_constant (gsm.of_le (by decide)) (sq.of_le (by decide)) q
    (equations.mono fun _ h=>h.2.1) (equations.mono fun _ h=>h.2.2.2)
  exact fconst.and gconst
end
end Ericksen.OneTwist
