import AppendixJ.JetRows

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1500000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Differentiate in the ambient polynomial ring and only then
evaluate. The point is fixed, while the column may be any of the 17. -/
def slope (x : Fin 17 → ℂ) (k : Fin 17) : P →ₗ[ℂ] ℂ :=
  (aeval x).toLinearMap.comp (pderiv k).toLinearMap

variable (x : Fin 17 → ℂ) (k : Fin 17)

theorem slope_apply (p : P) : slope x k p = eval x (pderiv k p) := by
  have e : (aeval (R := ℂ) x).toRingHom = eval x := by ext <;> simp
  exact DFunLike.congr_fun e (pderiv k p)

theorem slope_product (p q : P) (zero : aeval x q = 0) :
    slope x k (p * q) = aeval x p * slope x k q := by
  change aeval x (pderiv k (p*q)) = aeval x p * aeval x (pderiv k q)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,zero,zero_mul,add_zero]

/-- At zero velocity no second derivative of the forcing survives. -/
theorem slope_diff {n : ℕ} (b y : Fin n → P) (p : MvPolynomial (Fin n) ℂ)
    (zero : ∀ i, aeval x (y i) = 0) :
    slope x k (diff b y p) = diff (aeval x ∘ b) (slope x k ∘ y) p := by
  rw [diff,map_sum,diff]
  apply Finset.sum_congr rfl
  intro i _
  rw [slope_product _ _ _ _ (zero i),eval_map]
  rfl

theorem slope_transport (b : Fin 9 → P) (E : Fin 3 → Fin 6 → P)
    (zero : ∀ i j, aeval x (E i j) = 0) (p : Fin 3) :
    slope x k ∘ transport b E p =
      transport (aeval x ∘ b) (fun i => slope x k ∘ E i) p := by
  funext j
  rw [Function.comp_apply,transport,map_sum,transport]
  apply Finset.sum_congr rfl
  intro i _
  rw [slope_product _ _ _ _ (zero i j),map_coeff]
  rfl

theorem slope_top (d : Fin 3 → ℂ) (b : Fin 9 → P) (q : Fin 6 → P)
    (E : Fin 3 → Fin 6 → P) (i : Fin 3)
    (zy : ∀ j, aeval x (labelJet d b q i j) = 0) (ze : ∀ j, aeval x (E i j) = 0) (a : Fin 27) :
    slope x k (top d b q E i a) =
      diff (Fin.append (aeval x ∘ b) (aeval x ∘ q))
        (Fin.append (slope x k ∘ labelJet d b q i) (slope x k ∘ E i)) (forcing d a) := by
  have z : ∀ j, aeval x (Fin.append (labelJet d b q i) (E i) j) = 0 := by
    intro j
    induction j using @Fin.addCases 9 6 <;> simp [ze,zy]
  rw [top,slope_diff _ _ _ _ _ z,map_join,map_join]

end
end Ericksen.AppendixJ.Jet
