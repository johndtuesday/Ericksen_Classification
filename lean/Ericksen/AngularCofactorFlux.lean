import Ericksen.PhysicalInversePoisson

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The adjugate of the angular shape acting on the angular differential. -/
def angularCofactorWork (G : Mat) : Fin 2 → ℝ :=
  let H:=angularShape G
  let w:=angularCovector G
  ![H 1 1*w 0-H 0 1*w 1,H 0 0*w 1-H 0 1*w 0]

/-- Quadratic contraction of the angular cofactor with the radius differential. -/
def transverseShapeWeight (G : Mat) : ℝ :=
  angularCovector G 0*angularCofactorWork G 0+angularCovector G 1*angularCofactorWork G 1

/-- The radial row of the physical adjugate, in an arbitrary angular frame.
The first entry includes the angular correction to the reciprocal squared radius. -/
theorem radial_adjugate_readings (G : Mat) (sym : G.transpose=G) (vol : G.det=1) (nz : G 0 0≠0) :
    G.adjugate 0 0=1/G 0 0+transverseShapeWeight G/4 ∧
    ∀ i : Fin 2,G.adjugate 0 i.succ= -(G 0 0/2)*angularCofactorWork G i := by
  have flip (i j : Fin 3) : G j i=G i j := congrArg (fun m : Mat=>m i j) sym
  have h1:=flip 1 0
  have h2:=flip 2 0
  have h3:=flip 2 1
  constructor
  · conv_rhs => rw [←vol]
    simp [transverseShapeWeight,angularCofactorWork,angularCovector,angularShape,det_fin_three,adjugate_fin_three,h1,h2,h3]
    field_simp [nz];ring
  · intro i;fin_cases i <;>
      simp [angularCofactorWork,angularCovector,angularShape,adjugate_fin_three,h1,h2,h3] <;> field_simp [nz] <;> ring

/-- The two diagonal coefficients in the gradient-adapted angular frame as
functions of u and the squared gradient s on the regular set. -/
def transverseShape (L K u s : ℝ) := 1+4*(u^2-L*u+K-1/u)/s

/-- Longitudinal coefficient of the reconstructed shape in the same frame. -/
def longitudinalShape (L K u s : ℝ) := L/u-1-s/(4*u^2)-transverseShape L K u s

/-- The transverse quadratic contraction is sD, including in unaligned
parallel frames. This identifies its first derivatives by actual scalar germs. -/
theorem transverse_shape_reading (G : Mat) (sym : G.transpose=G) (vol : G.det=1)
    (nz : G 0 0≠0) (ns : gradientSquare G≠0) :
    transverseShapeWeight G=gradientSquare G*transverseShape G.trace G.adjugate.trace (G 0 0) (gradientSquare G) := by
  let u:=G 0 0
  let H:=angularShape G
  have inv:=shape_inverse_trace G sym vol nz
  have blocks:=spherical_shape_blocks G sym vol nz
  have diag (i : Fin 2) : G.adjugate i.succ i.succ=u^2*(H.trace-H i i) := by
    rw [blocks.2.2.1 i i, inv.1];simp [u,H];field_simp [nz];ring
  have tr : G.adjugate.trace=1/u+transverseShapeWeight G/4+u^2*H.trace := by
    have sum : H 0 0+H 1 1=H.trace := by simp [Matrix.trace,Fin.sum_univ_two]
    conv_lhs => simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply]
    have one:=diag 0;have two:=diag 1
    simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at one two
    rw [(radial_adjugate_readings G sym vol nz).1,one,two]
    dsimp only [u];linear_combination (norm := ring) -(G 0 0)^2*sum
  rw [show H.trace=_ from inv.2] at tr
  unfold transverseShape
  dsimp only [u] at tr
  rw [tr]
  field_simp [nz,ns];ring

end
end Ericksen.Plane.Dilation
