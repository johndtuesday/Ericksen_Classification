import Ericksen.SecondOrderInteriorSystem

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Matrix Ericksen.Local.Cartesian

/-- At a unit-determinant diagonal deformation gradient, the scalar pressure
equation obtained by elimination can have three different principal coefficients.
The displacement equations at the same jet have the Euclidean Laplacian. -/
theorem unequal_pressure_principal_coefficients :
    ∃ J : Mat,J.det=1 ∧ pressurePrincipalMatrix J=diagonal ![(1/4:ℝ),1,4] ∧
      ¬∃ c : ℝ,pressurePrincipalMatrix J=c • (1:Mat) := by
  let J : Mat:=diagonal ![2,1,(1/2:ℝ)]
  have gram : pressurePrincipalMatrix J=diagonal ![(1/4:ℝ),1,4]:=by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num +decide [Matrix.cons_val_two,J,pressurePrincipalMatrix,Matrix.adjugate_fin_three,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]
  refine ⟨J,by norm_num +decide [Matrix.cons_val_two,J,Matrix.det_diagonal,Fin.prod_univ_three],gram,?_⟩
  rintro ⟨c,eq⟩;rw [gram] at eq
  have a:=congrFun (congrFun eq 0) 0
  have b:=congrFun (congrFun eq 1) 1
  norm_num [Matrix.diagonal] at a b;linarith

end
end Ericksen.Variable
