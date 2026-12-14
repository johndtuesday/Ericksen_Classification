import Ericksen.SecondOrderInteriorSystem

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

open Ericksen.Repeated

/-- Cartesian matrix of the differential of an arbitrary scalar first-jet
constraint. Its i,j entry tests the elementary increment in that position. -/
def constraintGradient (D : (Fin 3→V)→ℝ) (J : Mat) : Mat :=
  fun i j=>fderiv ℝ D J (vecMulVec (basisVector i) (basisVector j))

/-- Constrained Laplace system with a scalar multiplier for an arbitrary
first-jet law D and arbitrary constraint level d. -/
def constraintResidual (D : (Fin 3→V)→ℝ) (d : ℝ) (J : Mat) (lap g : V) : V×ℝ :=
  (lap-(constraintGradient D J).mulVec g,D J-d)

/-- The determinant is analytic on the entire space of Cartesian matrices,
including singular matrices. -/
theorem determinant_jet_analytic (J : Fin 3→V) : AnalyticAt ℝ (fun A : Fin 3→V=>(Matrix.of A).det) J := by
  have ent (i j : Fin 3) : AnalyticAt ℝ (fun A : Fin 3→V=>A i j) J :=
    ((ContinuousLinearMap.proj j : V→L[ℝ]ℝ).analyticAt _).comp ((ContinuousLinearMap.proj i : (Fin 3→V)→L[ℝ]V).analyticAt _)
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  repeat' first | apply AnalyticAt.sub | apply AnalyticAt.add | apply AnalyticAt.neg | apply AnalyticAt.mul | exact ent _ _

/-- The true derivative of determinant in an arbitrary matrix direction is
the cofactor contraction. No inverse is taken. -/
theorem determinant_jet_differential (J H : Fin 3→V) :
    fderiv ℝ (fun A : Fin 3→V=>(Matrix.of A).det) J H=matrixPair (Matrix.of J).adjugate.transpose H := by
  let c : ℝ→Fin 3→V:=fun t=>J+t • H
  have path : HasDerivAt c H 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const (H : Fin 3→V)).const_add (J : Fin 3→V)
  have ent (i j : Fin 3) : HasDerivAt (fun s=>c s i j) (H i j) 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).mul_const (H i j)).const_add (J i j)
  have d:=curve_volume_rate (J:=fun t=>Matrix.of (c t)) ent
  have zero : c 0=J := by simp [c]
  have comp:=((determinant_jet_analytic (c 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 path).unique d
  change fderiv ℝ _ (c 0) H=matrixPair (Matrix.of (c 0)).adjugate.transpose H at comp
  rwa [zero] at comp

/-- The gradient in the generic constrained system is exactly the
Cartesian cofactor for D = determinant, with the correct transpose. -/
theorem determinant_constraint_gradient (J : Mat) :
    constraintGradient (fun A : Fin 3→V=>(Matrix.of A).det) J=J.adjugate.transpose := by
  ext i j
  simp [constraintGradient,determinant_jet_differential,matrixPair,vecMulVec,basisVector];rfl

/-- Specialization to unit determinant reproduces both nonlinear
neo-Hookean equations identically on every jet. -/
theorem determinant_constraint_residual (J : Mat) (lap g : V) :
    constraintResidual (fun A : Fin 3→V=>(Matrix.of A).det) 1 J lap g=mixedResidual J lap g := by
  simp only [constraintResidual,mixedResidual,determinant_constraint_gradient];rfl

end
end Ericksen.Variable
