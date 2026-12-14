import Ericksen.ExpandedCentralRows

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- The scalar values of the homogeneous part of the first kernel matrix. -/
def kernelVelocity (r : ℝ) (q : Fin 6 → ℝ) (i : Fin 3) (j : Fin 9) : ℝ :=
  match i.val,j.val with
  | 0,0 => (1 : ℝ) * q 0 + (((-r) / 2) : ℝ) * q 4
  | 0,2 => ((-(2 * r)) : ℝ) * q 1
  | 0,3 => (1 : ℝ) * q 2 + (1 : ℝ) * q 3
  | 0,4 => (((2 * r) + 2) : ℝ) * q 1
  | 0,7 => ((-1) : ℝ) * q 2
  | 0,8 => (((-r) / 2) : ℝ) * q 4
  | 1,1 => (1 : ℝ) * q 0
  | 1,2 => ((2 * ((r + 1))⁻¹ * r) : ℝ) * q 2
  | 1,3 => (1 : ℝ) * q 1
  | 1,5 => (((-r) / 2) : ℝ) * q 4
  | 1,6 => ((-(2 * ((r + 1))⁻¹)) : ℝ) * q 2
  | 1,7 => ((-1) : ℝ) * q 1 + (1 : ℝ) * q 5
  | 2,0 => (1 : ℝ) * q 1
  | 2,1 => (1 : ℝ) * q 2
  | 2,4 => (((-r) - 1) : ℝ) * q 4
  | 2,5 => (1 : ℝ) * q 3
  | 2,6 => (1 : ℝ) * q 4
  | 2,8 => (1 : ℝ) * q 5
  | _,_ => 0

/-- Direct comparison with the original sparse N matrix for every direction and slot. -/
theorem central_velocity_table (r : ℝ) (q : Fin 6 → ℝ) (i : Fin 3) (j : Fin 9) :
    centralVelocity r q i j=kernelVelocity r q i j := by
  fin_cases i <;> fin_cases j
  · change row (nRow r 0) q=(1 : ℝ) * q 0 + (((-r) / 2) : ℝ) * q 4
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 1) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 2) q=((-(2 * r)) : ℝ) * q 1
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 3) q=(1 : ℝ) * q 2 + (1 : ℝ) * q 3
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 4) q=(((2 * r) + 2) : ℝ) * q 1
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 5) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 6) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 7) q=((-1) : ℝ) * q 2
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 8) q=(((-r) / 2) : ℝ) * q 4
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 9) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 10) q=(1 : ℝ) * q 0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 11) q=((2 * ((r + 1))⁻¹ * r) : ℝ) * q 2
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 12) q=(1 : ℝ) * q 1
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 13) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 14) q=(((-r) / 2) : ℝ) * q 4
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 15) q=((-(2 * ((r + 1))⁻¹)) : ℝ) * q 2
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 16) q=((-1) : ℝ) * q 1 + (1 : ℝ) * q 5
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 17) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 18) q=(1 : ℝ) * q 1
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 19) q=(1 : ℝ) * q 2
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 20) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 21) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 22) q=(((-r) - 1) : ℝ) * q 4
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 23) q=(1 : ℝ) * q 3
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 24) q=(1 : ℝ) * q 4
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 25) q=0
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring
  · change row (nRow r 26) q=(1 : ℝ) * q 5
    dsimp [nRow,row,smul_eq_mul]
    all_goals try simp only [div_eq_mul_inv,mul_inv_rev]
    all_goals ring

/-- The left residual on the 99 third right-hand sides, at any chosen complementary slot. -/
def thirdResidualOn (r : ℝ) (K : Fin 99 → ℝ) (j : Fin 45) :=
  K (thirdComplement j)-thirdRows r (thirdSolve r K) (thirdComplement j)

/-- Sparse action of the actual third residual at complementary row 0. -/
theorem third_residual_row_0 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 0=((r)⁻¹ : ℝ) * K 2 + (((r + 1))⁻¹ : ℝ) * K 4 + (1 : ℝ) * K 6 := by
  change K 6 - (row (nRow r 6) (fun k : Fin 6 => thirdSolve r K (idx (0 : Fin 3) (idx (1 : Fin 3) k : Fin 18))) - row (nRow r 15) (fun k : Fin 6 => thirdSolve r K (idx (0 : Fin 3) (idx (0 : Fin 3) k : Fin 18))))=_
  dsimp [nRow,row,smul_eq_mul]
  try rw [show idx (0 : Fin 3) (idx (0 : Fin 3) (2 : Fin 6) : Fin 18)=(2 : Fin 54) by decide]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [0, ((K 2) * ((((r + 1))⁻¹ * r) + ((r + 1))⁻¹ - 1))]
  trans scalarHorner (r)⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero nr
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(K 2)), ((K 2) * (r + 1))]
  trans scalarHorner ((r + 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero ng
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring


/-- Sparse action of the actual third residual at complementary row 11. -/
theorem third_residual_row_11 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 11=((r)⁻¹ : ℝ) * K 29 + (((r + 1))⁻¹ : ℝ) * K 31 + (1 : ℝ) * K 33 := by
  change K 33 - (row (nRow r 6) (fun k : Fin 6 => thirdSolve r K (idx (1 : Fin 3) (idx (1 : Fin 3) k : Fin 18))) - row (nRow r 15) (fun k : Fin 6 => thirdSolve r K (idx (1 : Fin 3) (idx (0 : Fin 3) k : Fin 18))))=_
  dsimp [nRow,row,smul_eq_mul]
  try rw [show idx (1 : Fin 3) (idx (0 : Fin 3) (2 : Fin 6) : Fin 18)=(20 : Fin 54) by decide]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [0, ((K 29) * ((((r + 1))⁻¹ * r) + ((r + 1))⁻¹ - 1))]
  trans scalarHorner (r)⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero nr
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(K 29)), ((K 29) * (r + 1))]
  trans scalarHorner ((r + 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero ng
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring


/-- Sparse action of the actual third residual at complementary row 8. -/
theorem third_residual_row_8 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 8=(((r)⁻¹ * ((2 * r) + 2)) : ℝ) * K 8 + (1 : ℝ) * K 22 := by
  change K 22 - (row (nRow r 13) (fun k : Fin 6 => thirdSolve r K (idx (0 : Fin 3) (idx (2 : Fin 3) k : Fin 18))) - row (nRow r 22) (fun k : Fin 6 => thirdSolve r K (idx (0 : Fin 3) (idx (1 : Fin 3) k : Fin 18))))=_
  dsimp [nRow,row,smul_eq_mul]
  try rw [show idx (0 : Fin 3) (idx (1 : Fin 3) (4 : Fin 6) : Fin 18)=(10 : Fin 54) by decide]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  all_goals ring


/-- Sparse action of the actual third residual at complementary row 14. -/
theorem third_residual_row_14 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 14=((2 * (r)⁻¹) : ℝ) * K 32 + (1 : ℝ) * K 42 := by
  change K 42 - (row (nRow r 6) (fun k : Fin 6 => thirdSolve r K (idx (1 : Fin 3) (idx (2 : Fin 3) k : Fin 18))) - row (nRow r 24) (fun k : Fin 6 => thirdSolve r K (idx (1 : Fin 3) (idx (0 : Fin 3) k : Fin 18))))=_
  dsimp [nRow,row,smul_eq_mul]
  try rw [show idx (1 : Fin 3) (idx (0 : Fin 3) (4 : Fin 6) : Fin 18)=(22 : Fin 54) by decide]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  all_goals ring


/-- Sparse action of the actual third residual at complementary row 33. -/
theorem third_residual_row_33 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 33=((-1) : ℝ) * K 0 + (1 : ℝ) * K 8 + ((-1) : ℝ) * K 28 + (1 : ℝ) * K 81 := by
  change K 81 - (thirdSolve r K 6-thirdSolve r K 18)=_
  try dsimp [nRow,row,smul_eq_mul]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  all_goals ring


/-- Sparse action of the actual third residual at complementary row 37. -/
theorem third_residual_row_37 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 37=((-1) : ℝ) * K 12 + ((-1) : ℝ) * K 16 + ((-1) : ℝ) * K 68 + (1 : ℝ) * K 90 := by
  change K 90 - (thirdSolve r K 15-thirdSolve r K 39)=_
  try dsimp [nRow,row,smul_eq_mul]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  all_goals ring


/-- Sparse action of the actual third residual at complementary row 44. -/
theorem third_residual_row_44 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 44=(((r)⁻¹ / 2) : ℝ) * K 38 + ((-1) : ℝ) * K 52 + ((-1) : ℝ) * K 80 + (1 : ℝ) * K 98 := by
  change K 98 - (thirdSolve r K 35-thirdSolve r K 47)=_
  try dsimp [nRow,row,smul_eq_mul]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  all_goals ring


/-- Sparse action of the actual third residual at complementary row 22. -/
theorem third_residual_row_22 (r : ℝ) (nr : r≠0) (ng : r+1≠0) (K : Fin 99 → ℝ) :
    thirdResidualOn r K 22=((r)⁻¹ : ℝ) * K 56 + (((r + 1))⁻¹ : ℝ) * K 58 + (1 : ℝ) * K 60 := by
  change K 60 - (row (nRow r 6) (fun k : Fin 6 => thirdSolve r K (idx (2 : Fin 3) (idx (1 : Fin 3) k : Fin 18))) - row (nRow r 15) (fun k : Fin 6 => thirdSolve r K (idx (2 : Fin 3) (idx (0 : Fin 3) k : Fin 18))))=_
  dsimp [nRow,row,smul_eq_mul]
  try rw [show idx (2 : Fin 3) (idx (0 : Fin 3) (2 : Fin 6) : Fin 18)=(38 : Fin 54) by decide]
  all_goals dsimp [thirdSolve,hRight,row,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [0, ((K 56) * ((((r + 1))⁻¹ * r) + ((r + 1))⁻¹ - 1))]
  trans scalarHorner (r)⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero nr
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(K 56)), ((K 56) * (r + 1))]
  trans scalarHorner ((r + 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero ng
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring


end
end Ericksen.Plane
