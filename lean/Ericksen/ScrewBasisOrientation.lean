import Ericksen.PhysicalScrewBasis

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- In the oriented screw ruler the tangential row crossed with the axial
row gives the radial row, including for either sign of the original spin. -/
theorem screw_basis_cross_orientation (s : Generator 0) (ns : s.spin≠0) (u : V) :
    crossProduct (screwBasis s u 1) (screwBasis s u 2)=screwBasis s u 0 := by
  let G := dot s.spin s.spin
  let a := Real.sqrt G
  have pg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  have pa : 0<a := Real.sqrt_pos.mpr pg
  have aa : a^2=G := Real.sq_sqrt pg.le
  change crossProduct (a⁻¹ • u) (a⁻¹ • s.spin)=(-G⁻¹) • s.rotation u
  rw [s.rotation_eq_cross,map_smul,map_smul,LinearMap.smul_apply,smul_smul,←cross_anticomm s.spin u,smul_neg,←neg_smul]
  apply congrArg (fun t : ℝ => t • crossProduct s.spin u)
  field_simp [pg.ne',pa.ne']; nlinarith only [aa]

/-- At positive measured radius the actual radial/tangential/axial
triad is a proper orthogonal Cartesian ruler with determinant one. -/
theorem physical_screw_basis_proper (s : Generator 0) (ns : s.spin≠0) {c x : V} {δ : ℝ}
    (axis : s.rotation (s.field c)=0) (pd : 0<δ) (rad : orbitRadiusSq s c x=δ^2) :
    let B := screwBasis s (screwTangentialVelocity s x δ)
    B*B.transpose=1 ∧ B.det=1 := by
  intro B
  have ortho := (physical_screw_orthonormal s ns axis pd rad).1
  have cross : crossProduct (B 1) (B 2)=B 0 := screw_basis_cross_orientation s ns _
  refine ⟨?_,?_⟩
  · ext i j
    simpa only [mul_apply,transpose_apply,one_apply] using ortho i j
  · have same : (![B 0,B 1,B 2]:Mat)=B := by ext i j;fin_cases i <;> rfl
    rw [←same,←triple_product_eq_det,cross]
    simpa using ortho 0 0

end
end Ericksen.Plane.CylinderModes
