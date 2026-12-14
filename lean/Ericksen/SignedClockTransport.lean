import Ericksen.FinitePhysicalClocks

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Each fixed-time spatial derivative of the cutoff flow is inverted by
the derivative of the opposite time at the moved point. -/
theorem opposite_clock_derivatives {K : Set E} {R : E → E} (W : CompactFieldCutoff K R)
    (t : ℝ) (x v : E) :
    fderiv ℝ (fun y => cutoffFlow W (-t,y)) (cutoffFlow W (t,x))
      (fderiv ℝ (fun y => cutoffFlow W (t,y)) x v)=v := by
  let p := fun (t : ℝ) (y : E) => cutoffFlow W (t,y)
  have diff (s : ℝ) : Differentiable ℝ (p s) :=
    ((cutoff_flow_smooth W).differentiable (by norm_num)).comp ((differentiable_const s).prodMk differentiable_id)
  have eq : p (-t) ∘ p t=id := funext (cutoff_flow_inverse W t)
  have jac := fderiv_comp x (diff (-t) _) (diff t x)
  rw [eq,fderiv_id] at jac
  exact (DFunLike.congr_fun jac v).symm

/-- On one entire radial trajectory, the Lie bracket along that trajectory
transports the axial vector by exp(-t) for either sign of log-radius time.
No hypothesis about invariance of the entire cutoff set is used. -/
theorem signed_clock_axial_transport {K : Set E} {R Z : E → E} (W : CompactFieldCutoff K R)
    (x : E) (hr : ContDiff ℝ 1 R) (hz : Differentiable ℝ Z)
    (inside : ∀ t : ℝ,cutoffFlow W (t,x)∈K)
    (bracket : ∀ t : ℝ,let y := cutoffFlow W (t,x)
      fderiv ℝ Z y (R y)-fderiv ℝ R y (Z y)=Z y) (t : ℝ) :
    fderiv ℝ (fun y => cutoffFlow W (t,y)) x (Z x)=Real.exp (-t) • Z (cutoffFlow W (t,x)) := by
  let p := fun (s : ℝ) (y : E) => cutoffFlow W (s,y)
  have forward (a b : ℝ) (hb : 0≤b) :
      fderiv ℝ (p b) (p a x) (Z (p a x))=Real.exp (-b) • Z (p b (p a x)) := by
    apply (radial_flow_derivative_transport (cutoffFlow W) R Z (p a x) b hb hr hz
      (fun _ _ => (cutoff_flow_smooth W).contDiffAt) ?_
      (Eventually.of_forall (cutoff_flow_zero W)) ?_).2
    · intro s _
      exact cutoff_original_ode_germ W s _ ((cutoff_flow_add W s a x) ▸ inside (s+a))
    · intro s _
      simpa only [cutoff_flow_add,p] using bracket (s+a)
  by_cases ht : 0≤t
  · simpa only [p,cutoff_flow_zero] using forward 0 t ht
  · have back := forward t (-t) (by linarith)
    simp only [p,neg_neg,cutoff_flow_inverse] at back
    have inv := opposite_clock_derivatives W (-t) (cutoffFlow W (t,x)) (Z (cutoffFlow W (t,x)))
    rw [neg_neg,cutoff_flow_inverse,back,map_smul] at inv
    have mul := congrArg (Real.exp (-t) • ·) inv
    simpa only [smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] using mul

end
end Ericksen.Plane.CylinderModes
