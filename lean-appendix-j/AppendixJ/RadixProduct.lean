import AppendixJ.JetVariation

namespace Ericksen.AppendixJ.Radix
open MvPolynomial Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

local notation "P" n => MvPolynomial (Fin n) ℂ
variable {n : ℕ}

/-- A first variation at z. This also covers the two different
polynomial rings used in forming the Jacobian. -/
def ProductAt (z : Fin n → ℂ) (L : (P n) →ₗ[ℂ] ℂ) :=
  ∀ p q, L (p*q) = aeval z p * L q + aeval z q * L p

def along (z t : Fin n → ℂ) : (P n) →ₗ[ℂ] ℂ where
  toFun := diff z t
  map_add' p q := by simp only [diff,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by simp [diff,Finset.mul_sum,mul_assoc]

theorem along_apply (z t : Fin n → ℂ) (i : Fin n) :
    along z t (X i) = t i := by
  change diff z t (X i) = t i
  simp [diff,pderiv_X,Pi.single_apply,apply_ite]

theorem along_product (z t : Fin n → ℂ) : ProductAt z (along z t) := by
  intro p q
  change diff z t (p*q) = aeval z p * diff z t q + aeval z q * diff z t p
  simp only [diff,Derivation.leibniz,smul_eq_mul,map_add,map_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem slope_rule (z : Fin 17 → ℂ) (k : Fin 17) : ProductAt z (slope z k) := by
  intro p q
  change aeval z (pderiv k (p*q)) = aeval z p * aeval z (pderiv k q) +
    aeval z q * aeval z (pderiv k p)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

theorem slope_variable (z : Fin 17 → ℂ) (k i : Fin 17) :
    slope z k (X i) = if i = k then 1 else 0 := by
  simp [slope_apply,pderiv_X,Pi.single_apply,apply_ite,eq_comm]

variable {z : Fin n → ℂ} {L : (P n) →ₗ[ℂ] ℂ} (hL : ProductAt z L)
include hL

theorem ProductAt.stationary (p q : P n) (zero : aeval z q = 0) :
    L (p*q) = aeval z p * L q := by rw [hL p q,zero,zero_mul,add_zero]

theorem ProductAt.inner {m : ℕ} (x y : Fin m → P n) (p : P m)
    (zero : ∀ i, aeval z (y i) = 0) :
    L (diff x y p) = diff (aeval z ∘ x) (L ∘ y) p := by
  rw [diff,map_sum,diff]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL.stationary _ _ (zero i),Jet.eval_map]
  rfl

theorem ProductAt.bracket (b : Fin 9 → P n) (y : Fin 3 → Fin 9 → P n)
    (zero : ∀ i k, aeval z (y i k) = 0) (p k) :
    L (transport b y p k) = transport (aeval z ∘ b) (fun i => L ∘ y i) p k := by
  rw [transport,map_sum,transport]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL.stationary _ _ (zero i k),map_coeff]
  rfl

end
end Ericksen.AppendixJ.Radix
