import Ericksen.DevelopedCylinder

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The actual zero-pitch generator of rotation about the developed
Cartesian z-axis, with signed angular rate v. -/
def axisRotation (v : ℝ) : Generator 0 where
  translation := 0
  rotation := Cartesian.linear !![0,-v,0; v,0,0; 0,0,0]
  skew := by
    intro x y
    simp [Cartesian.linear_apply,dot,mulVec,dotProduct,Fin.sum_univ_three]
    ring

theorem axis_rotation_field (v : ℝ) (y : V) :
    (axisRotation v).field y = ![-v*y 1,v*y 0,0] := by
  simp [axisRotation,Generator.field,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]

private theorem rotation_column (R φ z v : ℝ) :
    (F3.rotation φ).mulVec ![0,R*v,0] = (axisRotation v).field (cyl R φ z) := by
  rw [axis_rotation_field]
  ext i; fin_cases i <;> simp [F3.rotation,cyl,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- The actual parameter derivative intertwines the two angular motions.
The target angular rate per unit source angle is κ. -/
theorem quotient_angular_column {R Z ψ : P → ℝ} {q : V} (κ u : ℝ)
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (dp : DifferentiableAt ℝ ψ (radiusHeight q)) :
    fderiv ℝ (quotientPlacement R Z ψ κ u) q (basisVector 1) =
      (axisRotation κ).field (quotientPlacement R Z ψ κ u q) := by
  rw [← mat_action,quotient_placement_jac κ u dR dZ dp,← mulVec_mulVec]
  let y := radiusHeight q
  have col : (!![partial₂ 0 R y,0,partial₂ 1 R y; R y*(u*partial₂ 0 ψ y),R y*κ,R y*(u*partial₂ 1 ψ y);
    partial₂ 0 Z y,0,partial₂ 1 Z y] : Mat).mulVec (basisVector 1) = ![0,R y*κ,0] := by
    ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,basisVector]
  rw [col]
  have rep : radiusHeight q = ![q 0,q 2] := by ext i; fin_cases i <;> rfl
  simpa only [y,quotientPlacement,← rep] using rotation_column (R y) (κ*q 1+u*ψ y) (Z y) κ

private theorem source_column (q : V) : fderiv ℝ F3.source q (basisVector 1) = (axisRotation 1).field (F3.source q) := by
  rw [← mat_action,F3.source_jac,← mulVec_mulVec]
  have mid : (F3.scaleColumns (q 0)).mulVec (basisVector 1) = ![0,q 0*1,0] := by
    ext i; fin_cases i <;> simp [F3.scaleColumns,mulVec,dotProduct,Fin.sum_univ_three,basisVector]
  rw [mid]
  exact rotation_column _ _ _ _

/-- The parameter agreement pushes forward the unit source rotation on
a Cartesian neighborhood, as required by the pressure-slope theorem. -/
theorem rotation_intertwines_on_germ {f : V → V} {R Z ψ : P → ℝ} {q : V} {κ u : ℝ}
    (hr : 0 < q 0) (diff : ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y)
    (regular : ∀ᶠ t in 𝓝 q,DifferentiableAt ℝ R (radiusHeight t) ∧ DifferentiableAt ℝ Z (radiusHeight t) ∧
      DifferentiableAt ℝ ψ (radiusHeight t))
    (agree : f ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) :
    ∀ᶠ y in 𝓝 (F3.source q), DifferentiableAt ℝ f y ∧
      fderiv ℝ f y ((axisRotation 1).field y)=(axisRotation κ).field (f y) := by
  rw [← F3.source_map_nhds q hr]
  apply Filter.eventually_map.mpr
  filter_upwards [(F3.source_smooth q).continuousAt.eventually diff,regular,agree.eventuallyEq_nhds] with p df reg eq
  refine ⟨df,?_⟩
  have H := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (basisVector 1)
  rw [fderiv_comp p df ((F3.source_smooth p).differentiableAt le_rfl),ContinuousLinearMap.comp_apply,source_column,
    quotient_angular_column κ u reg.1 reg.2.1 reg.2.2] at H
  exact H.trans (congrArg (axisRotation κ).field eq.self_of_nhds.symm)

private theorem polar_adjugate_axes (p : V) :
    (chartJac F3.source p).adjugate*F3.rotation (p 1) = !![p 0,0,0; 0,1,0; 0,0,p 0] := by
  rw [chartJac_eq ((F3.source_smooth p).differentiableAt le_rfl),F3.source_jac,adjugate_mul_distrib,
    Matrix.mul_assoc,adjugate_mul,F3.rotation_det,one_smul,mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,adjugate_fin_three]

/-- The Piola flux of the source Gram against the physical unit rotation,
in the order radius, angle, height. The middle component is independent
of angle and therefore drops out of its divergence. -/
def angularFlux (R ψ : P → ℝ) (κ u : ℝ) (p : V) : V :=
  let y := radiusHeight p
  ![κ*u*(y 0*(R y)^2*partial₂ 0 ψ y),κ^2*(R y)^2/y 0,κ*u*(y 0*(R y)^2*partial₂ 1 ψ y)]

theorem piola_angular_flux_at {f : V → V} {R Z ψ : P → ℝ} {p : V} {κ u : ℝ}
    (hr : 0 < p 0) (df : DifferentiableAt ℝ f (F3.source p))
    (dR : DifferentiableAt ℝ R (radiusHeight p)) (dZ : DifferentiableAt ℝ Z (radiusHeight p))
    (dp : DifferentiableAt ℝ ψ (radiusHeight p))
    (agree : f ∘ F3.source =ᶠ[𝓝 p] quotientPlacement R Z ψ κ u) :
    piolaFlux F3.source (killingFlux (pullMetric f) (axisRotation 1)) p=angularFlux R ψ κ u p := by
  let y := radiusHeight p
  let E := F3.rotation (p 1)
  let A := quotientPlacement R Z ψ κ u
  have C : pullMetric f (F3.source p) = E*(cylindricalGram A p)*E.transpose := by
    rw [pullMetric,chartJac_eq df,cartesian_gram_of_polar_germ hr df agree]
    simp only [rotatedCylinderTensor,F3.source,cylinder_axes_at_polar hr,E,A]
  have field : (axisRotation 1).field (F3.source p) = E.mulVec ![0,p 0,0] := by
    simpa [E] using (rotation_column (p 0) (p 1) (p 2) 1).symm
  change (chartJac F3.source p).adjugate.mulVec ((pullMetric f (F3.source p)).mulVec _) = _
  rw [C,field]
  have cancel : E.transpose.mulVec (E.mulVec ![0,p 0,0])=![0,p 0,0] := by
    rw [mulVec_mulVec,show E.transpose*E=1 from F3.rotation_transpose_mul _,one_mulVec]
  simp only [← mulVec_mulVec]
  rw [cancel,mulVec_mulVec _ _ E,polar_adjugate_axes]
  let N : Mat := !![partial₂ 0 R y,0,partial₂ 1 R y; R y*(u*partial₂ 0 ψ y),R y*κ,R y*(u*partial₂ 1 ψ y);
    partial₂ 0 Z y,0,partial₂ 1 Z y]*F3.scaleColumns (p 0)⁻¹
  have G : cylindricalGram A p = N.transpose*N := by
    dsimp only [A,cylindricalGram]
    rw [quotient_placement_jac κ u dR dZ dp,Matrix.mul_assoc,transpose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  rw [G,← mulVec_mulVec]
  change _ = ![κ*u*(p 0*(R y)^2*partial₂ 0 ψ y),κ^2*(R y)^2/p 0,κ*u*(p 0*(R y)^2*partial₂ 1 ψ y)]
  ext i
  fin_cases i <;> simp [N,F3.scaleColumns,mulVec,dotProduct,mul_apply,Fin.sum_univ_three,hr.ne'] <;> ring

end
end Ericksen.Plane.Meridian
