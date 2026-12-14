import Ericksen.MeridianOrbitEnergy

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The covector of a scalar observable pulled back by a square gradient obeys
the adjugate metric identity, without dividing by its determinant. -/
theorem gram_adjugate_covector (A : Mat) (v : V) :
    dotProduct (A.mulVec v) ((A*A.transpose).adjugate.mulVec (A.mulVec v)) =
      (A*A.transpose).det*dotProduct v v := by
  have mat : A.transpose*((A*A.transpose).adjugate*A)=(A*A.transpose).det • (1:Mat) := by
    rw [adjugate_mul_distrib,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,mul_adjugate,smul_smul,det_mul,det_transpose]
  calc
    _ = dotProduct (((A*A.transpose).adjugate*A).mulVec v) (A.mulVec v) := by rw [←mulVec_mulVec,dotProduct_comm]
    _ = dotProduct ((A.transpose*((A*A.transpose).adjugate*A)).mulVec v) v := by
      rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec]
    _ = _ := by rw [mat,smul_mulVec_assoc,one_mulVec,smul_dotProduct,smul_eq_mul]

/-- In a pure target rotation the squared norm of the centripetal acceleration
equals angular speed squared times orbit speed squared. -/
theorem pure_acceleration_norm (t : Generator 0) (pure : dot t.spin t.translation=0) (y : V) :
    dotProduct (t.rotation (t.field y)) (t.rotation (t.field y))=dot t.spin t.spin*speedSq t y := by
  have perp : dotProduct t.spin (t.field y)=0 := by
    simp [Generator.field,t.rotation_eq_cross,show dotProduct t.spin t.translation=0 from pure]
  rw [t.rotation_eq_cross,cross_dot_cross,perp,zero_mul,sub_zero]; rfl

/-- The determinant of the measured strain is fixed by the labelled spectrum on the actual set. -/
theorem actual_strain_determinant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) : (cylindricalMatrix d G x).det=∏ i,d i := by
  rw [show cylindricalMatrix d G x=_ from strain_factor d G x,BlockStress.conjugate,det_mul,det_mul,
    det_diagonal,det_transpose]
  have eq := congrArg Matrix.det (physical_direction_matrix pos inj mem)
  rw [det_mul,det_transpose,det_one] at eq
  linear_combination (∏ i,d i)*eq

/-- The nonlinear eikonal identity for the target orbit radius is an equation on
the actual normalized state and its two physical meridian derivatives. -/
theorem actual_speed_eikonal {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    G*dotProduct (speedCovector d G x) ((cylindricalMatrix d G x).adjugate.mulVec (speedCovector d G x))=
      4*H*(∏ i,d i)*stateStrain d G 1 1 x := by
  have determinant := actual_strain_determinant pos inj mem
  obtain ⟨f,s,t,r,hr,ss,_,hg,hh,sp,tp,push,_,_,_,rfl⟩ := mem
  subst G; subst H
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let D : Mat := physicalDirections f s r
  let A := placedRows f D
  let x := normMark f t r
  let C := cylindricalMatrix d G x
  let g := speedCovector d G x
  let Vt := t.rotation (t.field f.point)
  have gram : C=A*A.transpose := placed_rows_gram f s t hr pos inj push
  have eq : (G*r) • g=(-2:ℝ) • A.mulVec Vt := physical_speed_covector f s t hr ss sp pos inj push
  have energy := congrArg (fun w : V => dotProduct w (C.adjugate.mulVec w)) eq
  change dotProduct ((G*r) • g) (C.adjugate.mulVec ((G*r) • g))=
    dotProduct ((-2:ℝ) • A.mulVec Vt) (C.adjugate.mulVec ((-2:ℝ) • A.mulVec Vt)) at energy
  simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at energy
  have phys : dotProduct (A.mulVec Vt) (C.adjugate.mulVec (A.mulVec Vt))=
      (∏ i,d i)*(H*speedSq t f.point) := by
    rw [gram,gram_adjugate_covector,←gram,show C.det=_ from determinant,pure_acceleration_norm t tp]
  rw [phys,←physical_speed_reading f s t hr ss pos inj push] at energy
  have sg : 0<G := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
    (fun e => ss (dotProduct_self_eq_zero.mp e.symm))
  change G*dotProduct g (C.adjugate.mulVec g)=4*H*(∏ i,d i)*stateStrain d G 1 1 x
  apply mul_left_cancel₀ (a:=G*r^2) (mul_ne_zero sg.ne' (pow_ne_zero _ hr.ne'))
  linear_combination energy

/-- Expansion along the radial and axial entries of a covector whose angular
component vanishes. This formula uses actual Cartesian stress components. -/
theorem meridian_adjugate_form (M : Mat) (a b : ℝ) :
    dotProduct (![a,0,b] : V) (M.adjugate.mulVec ![a,0,b]) =
      (M 1 1*M 2 2-M 1 2*M 2 1)*a^2 +
      ((M 0 1*M 1 2-M 0 2*M 1 1)+(M 1 0*M 2 1-M 1 1*M 2 0))*a*b+
      (M 0 0*M 1 1-M 0 1*M 1 0)*b^2 := by
  simp [adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three]; ring

end
end Ericksen.Plane.CylinderModes
