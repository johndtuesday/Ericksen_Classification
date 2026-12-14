import Ericksen.PolarAlignedDirectorBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The differentiated horizontal eigenvector equation at a single mark.
The identity may hold only as a germ. The derivative is tested on an
arbitrary physical displacement. -/
theorem pole_block_derivative_identity (A : P→P→L[ℝ]P) (b u : P→P) (x v : P)
    (da : DifferentiableAt ℝ A x) (du : DifferentiableAt ℝ u x)
    (law : (fun y=>A y (u y)) =ᶠ[𝓝 x] b) :
    A x (fderiv ℝ u x v)=fderiv ℝ b x v-(fderiv ℝ A x v) (u x) := by
  have eq:=DFunLike.congr_fun (law.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_clm_apply da du] at eq
  change A x (fderiv ℝ u x v)+(fderiv ℝ A x v) (u x)=_ at eq
  exact eq_sub_of_add_eq eq

/-- An inverse bound for the horizontal block converts a radius-sized
right hand side into a radius-sized tilt and a bounded true derivative.
Only the radius-weighted first derivative of the block is needed. -/
theorem pole_separated_block_derivative (A : P→P→L[ℝ]P) (b u : P→P) (x : P)
    {r K M F G : ℝ} (pk : 0≤K) (pm : 0≤M) (pf : 0≤F)
    (da : DifferentiableAt ℝ A x) (du : DifferentiableAt ℝ u x)
    (law : (fun y=>A y (u y)) =ᶠ[𝓝 x] b) (gap : ∀ v,‖v‖≤K*‖A x v‖)
    (block : r*‖fderiv ℝ A x‖≤M) (force : ‖b x‖≤F*r) (df : ‖fderiv ℝ b x‖≤G) :
    ‖u x‖≤K*F*r ∧ ‖fderiv ℝ u x‖≤K*(G+M*(K*F)) := by
  have atMark : A x (u x)=b x:=law.self_of_nhds
  have val:=(gap (u x)).trans (mul_le_mul_of_nonneg_left (atMark ▸ force : ‖A x (u x)‖≤F*r) pk)
  rw [←mul_assoc] at val
  have pg:=(norm_nonneg _).trans df
  refine ⟨val,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have app:=((fderiv ℝ A x v).le_opNorm (u x)).trans
    (mul_le_mul ((fderiv ℝ A x).le_opNorm v) val (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have err : ‖(fderiv ℝ A x v) (u x)‖≤(M*(K*F))*‖v‖:=app.trans (by
    calc
      _ = (r*‖fderiv ℝ A x‖)*(K*F*‖v‖):=by ring
      _ ≤ M*(K*F*‖v‖):=mul_le_mul_of_nonneg_right block (by positivity)
      _ = _:=by ring)
  calc
    _ ≤ K*‖A x (fderiv ℝ u x v)‖:=gap _
    _ ≤ K*(G*‖v‖+(M*(K*F))*‖v‖):=by
      apply mul_le_mul_of_nonneg_left _ pk;rw [pole_block_derivative_identity A b u x v da du law]
      exact (norm_sub_le ..).trans (add_le_add (((fderiv ℝ b x).le_opNorm v).trans (mul_le_mul_of_nonneg_right df (norm_nonneg _))) err)
    _ = _:=by ring

end
end Ericksen.Plane.Dilation
