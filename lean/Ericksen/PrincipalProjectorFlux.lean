import Ericksen.RegularSphereSectionEnergy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.sum_product_derivative from Ericksen.CartesianFlux

/-- Product rule for the flux of a variable Cartesian vector through a
tensor. The transpose reflects the repository's row-divergence convention. -/
theorem variable_tensor_flux (T : V→Mat) (Z : V→V) (x : V)
    (dt : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) x) (dz : DifferentiableAt ℝ Z x) :
    vectorDiv (fun z=>(T z).transpose.mulVec (Z z)) x =
    dot (divergence T x) (Z x)+∑ i,∑ j,T x j i*(fderiv ℝ Z x (basisVector i)) j := by
  have row (j i : Fin 3) : partialD i (fun z=>Z z j) x=(fderiv ℝ Z x (basisVector i)) j:=
    DFunLike.congr_fun (((ContinuousLinearMap.proj j : V→L[ℝ] ℝ).hasFDerivAt.comp x dz.hasFDerivAt).fderiv) _
  simp only [vectorDiv,mulVec,dotProduct,transpose_apply,Ericksen.Phase.sum_product_derivative (fun j=>dt j _) (differentiableAt_pi.mp dz),
    Finset.sum_add_distrib,row]
  rw [add_comm];congr 1
  rw [Finset.sum_comm];simp only [dot,divergence,Finset.sum_mul,dotProduct]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _;apply mul_comm

/-- For the rank-one tensor of a differentiable direction field the flux
defect is exactly the diagonal derivative of the tested vector field.
For a unit direction this tensor is its orthogonal projector. -/
theorem direction_projector_flux (e Z : V→V) (x : V) (de : DifferentiableAt ℝ e x) (dz : DifferentiableAt ℝ Z x) :
    let P:=fun z=>vecMulVec (e z) (e z)
    vectorDiv (fun z=>(P z).mulVec (Z z)) x=
      dot (divergence P x) (Z x)+dot (e x) (fderiv ℝ Z x (e x)) := by
  intro P
  have sym (z : V) : (P z).transpose=P z:=by ext i j;exact mul_comm _ _
  have eq:=variable_tensor_flux P Z x (fun i j=>(differentiableAt_pi.mp de i).mul (differentiableAt_pi.mp de j)) dz
  simp only [sym] at eq
  rw [eq];congr 1;rw [←mat_action]
  change (∑ i,∑ j,(e x j*e x i)*(fderiv ℝ Z x (basisVector i)) j)=∑ j,e x j*∑ i,jac Z x j i*e x i
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;unfold jac;ring

end
end Ericksen.Plane.Dilation
