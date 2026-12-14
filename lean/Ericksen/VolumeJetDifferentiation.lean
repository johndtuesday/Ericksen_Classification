import Ericksen.FiniteMaterialPressure

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Frobenius contraction, keeping the material and spatial indices in
their original positions. -/
def matrixPair (A H : Mat) : ℝ := ∑ i,∑ j,A i j*H i j

/-- The first variation of the cofactor, polarized from its quadratic
Cartesian polynomial. This formula also holds at a singular matrix. -/
def cofactorRate (J H : Mat) : Mat :=
  (J+H).adjugate.transpose-J.adjugate.transpose-H.adjugate.transpose

/-- Apply a Cartesian partial to each matrix entry separately. -/
def matrixPartial (k : Fin 3) (J : V→Mat) (x : V) : Mat :=
  fun i j=>partialD k (fun y=>J y i j) x

/-- Jacobi's determinant differential, including at a singular matrix,
for an arbitrary curve with differentiable entries. -/
theorem curve_volume_rate {J : ℝ→Mat} {t : ℝ} {H : Mat}
    (d : ∀ i j,HasDerivAt (fun s=>J s i j) (H i j) t) :
    HasDerivAt (fun s=>(J s).det) (matrixPair (J t).adjugate.transpose H) t := by
  have h:=(((d 0 0).mul (d 1 1)).mul (d 2 2)
    |>.sub (((d 0 0).mul (d 1 2)).mul (d 2 1))
    |>.sub (((d 0 1).mul (d 1 0)).mul (d 2 2))
    |>.add (((d 0 1).mul (d 1 2)).mul (d 2 0))
    |>.add (((d 0 2).mul (d 1 0)).mul (d 2 1))
    |>.sub (((d 0 2).mul (d 1 1)).mul (d 2 0)))
  convert h using 1
  · funext s;rw [det_fin_three]
  · simp [matrixPair,Fin.sum_univ_three,adjugate_fin_three];ring

/-- All nine entries of the true differentiated cofactor are given
by polarization of the cofactor polynomial on the measured increment. -/
theorem partial_cofactor_rate {J : V→Mat} {x : V} (d : ∀ i j,DifferentiableAt ℝ (fun z=>J z i j) x)
    (k : Fin 3) :
    matrixPartial k (fun z=>(J z).adjugate.transpose) x=cofactorRate (J x) (matrixPartial k J x) := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [matrixPartial,cofactorRate,adjugate_fin_three,partialD,fderiv_sub,fderiv_add,
      fderiv_mul,fderiv_neg,d, (d _ _).mul (d _ _), (d _ _).neg.mul (d _ _),mul_add,add_mul] <;> ring

/-- A Cartesian derivative of unit volume annihilates the cofactor
contraction with the measured first variation of the Jacobian. -/
theorem volume_tangent_constraint {J : V→Mat} {x : V}
    (d : ∀ i j,DifferentiableAt ℝ (fun z=>J z i j) x) (v : ∀ᶠ z in 𝓝 x,(J z).det=1) (k : Fin 3) :
    matrixPair (J x).adjugate.transpose (matrixPartial k J x)=0 := by
  let path:=fun t : ℝ=>x+t • basisVector k
  have at0 : path 0=x := by simp [path]
  have vel : HasDerivAt path (basisVector k) 0 := by simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const (basisVector k)).const_add x
  have coeff (i j : Fin 3) : HasDerivAt (fun t=>J (path t) i j) (matrixPartial k J x i j) 0 := by
    have h:HasFDerivAt (fun z=>J z i j) (fderiv ℝ (fun z=>J z i j) x) (path 0):=at0.symm ▸ (d i j).hasFDerivAt
    exact h.comp_hasDerivAt 0 vel
  have det:=curve_volume_rate (J:=J ∘ path) coeff
  have lim : Tendsto path (𝓝 0) (𝓝 x) := at0 ▸ vel.continuousAt
  have flat : (fun t=>(J (path t)).det) =ᶠ[𝓝 0] fun _=>1 := lim.eventually v
  have eq := det.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq flat)
  simpa only [Function.comp_apply,at0] using eq

end
end Ericksen.Variable
