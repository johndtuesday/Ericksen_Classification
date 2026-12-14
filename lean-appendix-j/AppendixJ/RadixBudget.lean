import AppendixJ.RadixTable

namespace Ericksen.AppendixJ.Radix
open Finset Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Interpreting exactly the same expressions over the reals. -/
def model (x y : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of fun i j => Form.read x y (entry i j)

theorem row_bound (i j : Fin 14) :
    Bound (fun x y => model x y i j) 4096 (budgets i) :=
  (entry i j).bound.weaken (entry_bounds i j).1 (entry_bounds i j).2

theorem permutation_bound (σ : Equiv.Perm (Fin 14)) :
    Bound (fun x y => Equiv.Perm.sign σ • ∏ i, model x y (σ i) i) (4096^14) 61 := by
  have a := Bound.product univ (fun i x y => model x y (σ i) i) (fun i => budgets (σ i))
    (m := 4096) (fun i _ => row_bound _ _)
  rw [card_univ,Fintype.card_fin,Equiv.sum_comp σ budgets,total_budget] at a
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h,one_smul] using a
  · simpa only [h,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul] using a.neg

theorem expansion_bound {n m d : ℕ} (A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (a : ∀ σ : Equiv.Perm (Fin n),
      Bound (fun x y => Equiv.Perm.sign σ • ∏ i, A x y (σ i) i) m d) :
    Bound (fun x y => (A x y).det) (Nat.factorial n * m) d := by
  have b := Bound.sum univ
    (fun (σ : Equiv.Perm (Fin n)) x y => Equiv.Perm.sign σ • ∏ i, A x y (σ i) i)
    (fun σ _ => a σ)
  simp only [Matrix.det_apply]
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at b
  exact b

theorem determinant_bound :
    Bound (fun x y => (model x y).det) (Nat.factorial 14 * 4096^14) 61 :=
  expansion_bound model permutation_bound

theorem lhs_bound :
    Bound (fun x y => (model x y).det * (y-1)^12) (2^218) 61 := by
  have unit : Bound (fun _ _ => (1:ℝ)) 1 0 := by simpa using constant 1
  exact (determinant_bound.mul ((second.sub unit).pow 12)).weaken
    (by decide +kernel) (by decide)

end
end Ericksen.AppendixJ.Radix
