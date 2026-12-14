import Ericksen.PolarTensorKinematics

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
local instance : NormedAddCommGroup Mat := inferInstanceAs (NormedAddCommGroup (Fin 3→V))
local instance : NormedSpace ℝ Mat := inferInstanceAs (NormedSpace ℝ (Fin 3→V))

/-- Directional variation of a matrix field acting on a fixed Cartesian vector. -/
theorem polar_fixed_action_derivative (S : V→Mat) (x v w : V) (dS : DifferentiableAt ℝ S x) :
    fderiv ℝ (fun y=>(S y).mulVec w) x v=(fderiv ℝ S x v).mulVec w := by
  let L:=fun y : V=>(S y).mulVec w
  have dL : DifferentiableAt ℝ L x:=by
    apply differentiableAt_pi.mpr;intro i
    exact DifferentiableAt.sum (u:=Finset.univ) fun j _=>((differentiableAt_pi.mp (differentiableAt_pi.mp dS i) j).mul_const (w j))
  have ray : HasDerivAt (fun t : ℝ=>x+t • v) v 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have start : x+(0:ℝ) • v=x:=by simp
  have A:=dS.hasFDerivAt.comp_hasDerivAt_of_eq 0 ray start.symm
  have B:=dL.hasFDerivAt.comp_hasDerivAt_of_eq 0 ray start.symm
  simpa using B.unique (polar_matrix_action_rate A (hasDerivAt_const (0:ℝ) w))

/-- The angular component of column divergence is the sum of three Cartesian strain
derivatives in the instantaneous cylindrical basis. No symmetry is imposed. -/
theorem polar_column_divergence (S : V→Mat) (x : V) (t : ℝ) (ds : DifferentiableAt ℝ S x) :
    let R:=tubeRadialUnit t;let Vt:=tubeAngularUnit t;let Z:=basisVector 2
    let L:=fderiv ℝ S x
    dot (divergence (fun y=>(S y).transpose) x) Vt=
      dot R ((L R).mulVec Vt)+dot Vt ((L Vt).mulVec Vt)+dot Z ((L Z).mulVec Vt) := by
  intro R Vt Z L
  let D : Mat:=![R,Vt,Z]
  let F:=fun y=>(S y).mulVec Vt
  have reg (i j : Fin 3) : DifferentiableAt ℝ (fun y=>(S y).transpose i j) x:=
    differentiableAt_pi.mp (differentiableAt_pi.mp ds j) i
  have dF : DifferentiableAt ℝ F x:=by
    apply differentiableAt_pi.mpr;intro i
    exact DifferentiableAt.sum (u:=Finset.univ) fun j _=>(reg j i).mul_const (Vt j)
  have trace:=pressure_divergence_in_ruler dF D (cylindrical_unit_ruler t)
  rw [←contracted_row_div _ _ _ reg]
  change vectorDiv F x=_
  rw [trace,Fin.sum_univ_three]
  change dot R (fderiv ℝ F x R)+dot Vt (fderiv ℝ F x Vt)+dot Z (fderiv ℝ F x Z)=_
  simp only [F,polar_fixed_action_derivative S x _ Vt ds,L]

/-- The radial shear, angular normal stress and axial shear in the instantaneous physical
basis, with the off-diagonal entries read in the angular column. -/
def polarColumnReadings (S : V→Mat) (u φ z : ℝ) : V :=
  let Sx:=S (cyl u φ z)
  let et:=tubeAngularUnit φ
  ![dot (tubeRadialUnit φ) (Sx.mulVec et),dot et (Sx.mulVec et),dot (basisVector 2) (Sx.mulVec et)]

/-- The radial and axial partials are fixed-basis readings of the Cartesian tensor
derivative. The angular partial of normal stress includes both basis derivatives. -/
theorem polar_column_reading_partials (S : V→Mat) (u φ z : ℝ)
    (ds : DifferentiableAt ℝ S (cyl u φ z)) :
    let R:=tubeRadialUnit φ;let Vt:=tubeAngularUnit φ;let Z:=basisVector 2
    let L:=fderiv ℝ S (cyl u φ z);let B:=S (cyl u φ z)
    HasDerivAt (fun r=>polarColumnReadings S r φ z 0) (dot R ((L R).mulVec Vt)) u ∧
    HasDerivAt (fun t=>polarColumnReadings S u t z 1)
      (u*dot Vt ((L Vt).mulVec Vt)-dot R (B.mulVec Vt)-dot Vt (B.mulVec R)) φ ∧
    HasDerivAt (fun s=>polarColumnReadings S u φ s 2) (dot Z ((L Z).mulVec Vt)) z := by
  intro R Vt Z L B
  obtain ⟨dr,dt,dz,_,det⟩:=cylindrical_path_rates u φ z
  refine ⟨?_,?_,?_⟩
  · simpa only [dot,zero_mul,Finset.sum_const_zero,Pi.zero_apply,mulVec_zero,mul_zero,zero_add,add_zero] using
      polar_tensor_reading_rate (ds.hasFDerivAt.comp_hasDerivAt u dr) (hasDerivAt_const u R) (hasDerivAt_const u Vt)
  · have rate:=polar_tensor_reading_rate (ds.hasFDerivAt.comp_hasDerivAt φ dt) det det
    change HasDerivAt _ (dot (-R) (B.mulVec Vt)+dot Vt ((L (u • Vt)).mulVec Vt)+dot Vt (B.mulVec (-R))) φ at rate
    apply rate.congr_deriv
    change dotProduct _ _+dotProduct _ _+dotProduct _ _=_
    rw [map_smul,smul_mulVec_assoc,mulVec_neg,neg_dotProduct,dotProduct_neg,dotProduct_smul,smul_eq_mul]
    change _=u*dotProduct _ _-dotProduct _ _-dotProduct _ _;ring
  · simpa only [dot,zero_mul,Finset.sum_const_zero,Pi.zero_apply,mulVec_zero,mul_zero,zero_add,add_zero] using
      polar_tensor_reading_rate (ds.hasFDerivAt.comp_hasDerivAt z dz) (hasDerivAt_const z Z) (hasDerivAt_const z Vt)

end
end Ericksen.Plane.Dilation
