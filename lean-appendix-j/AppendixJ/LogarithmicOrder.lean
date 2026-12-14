import AppendixJ.LocalPowers

set_option maxHeartbeats 1700000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K}
  {t : O} (δ : Derivation ℂ K K) (r : K →ₗ[ℂ] ℂ)

/-- The residue on the coefficient of a logarithmic differential. -/
noncomputable def logValue (a : K) := r (δ a / a)

theorem logValue_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    logValue δ r (a*b) = logValue δ r a + logValue δ r b := by
  unfold logValue
  rw [← map_add,δ.leibniz,smul_eq_mul,smul_eq_mul]
  congr 1
  field_simp
  ring

theorem logValue_inv {a : K} (ha : a ≠ 0) :
    logValue δ r a⁻¹ = -logValue δ r a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← logValue_mul δ r (inv_ne_zero ha) ha,inv_mul_cancel₀ ha]
  simp [logValue]

/-- The two local tests suffice for all nonzero rational functions. -/
structure LogTests (t : O) (δ : Derivation ℂ K K) (r : K →ₗ[ℂ] ℂ) : Prop where
  parameter : LocalParameter O t
  simple : logValue δ r (t : K) = 1
  units : ∀ a : O, IsUnit a → logValue δ r (a : K) = 0

variable {δ r} (H : LogTests t δ r)
include H

theorem LogTests.on_ring (a : O) (nz : (a : K) ≠ 0) :
    ∃ n : ℕ, logValue δ r (a : K) = (n : ℂ) ∧ (n = 0 → IsUnit a) := by
  obtain ⟨n,u,hu,e⟩ := H.parameter.factor a (fun z => nz (congrArg Subtype.val z))
  have nt : (t : K) ≠ 0 := fun z => H.parameter.nz (Subtype.ext z)
  have nu : (u : K) ≠ 0 := fun z => hu.ne_zero (Subtype.ext z)
  refine ⟨n,?_,fun z => by rw [e,z,pow_zero,one_mul]; exact hu⟩
  rw [e,Subring.coe_mul,Subring.coe_pow,logValue_mul δ r (pow_ne_zero _ nt) nu,H.units u hu,
    add_zero]
  clear e
  induction n with
  | zero => simp [logValue]
  | succ n ih => rw [pow_succ,logValue_mul δ r (pow_ne_zero _ nt) nt,ih,H.simple,Nat.cast_succ]

theorem LogTests.integral (a : K) : ∃ n : ℤ, logValue δ r a = (n : ℂ) := by
  by_cases z : a = 0
  · exact ⟨0,by simp [z,logValue]⟩
  rcases H.parameter.dichotomy a z with reg|reg
  · obtain ⟨n,h,_⟩ := H.on_ring ⟨a,reg⟩ z
    exact ⟨n,by rw [Int.cast_natCast]; exact h⟩
  · obtain ⟨n,h,_⟩ := H.on_ring ⟨a⁻¹,reg⟩ (inv_ne_zero z)
    exact ⟨-(n : ℤ),by rw [Int.cast_neg,Int.cast_natCast,← h,logValue_inv δ r z,neg_neg]⟩

noncomputable def LogTests.index (H : LogTests t δ r) (a : K) : ℤ :=
  Classical.choose (H.integral a)

theorem LogTests.cast_index (a : K) : logValue δ r a = (H.index a : ℂ) :=
  Classical.choose_spec (H.integral a)

theorem LogTests.additive (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    H.index (a*b) = H.index a + H.index b := by
  apply (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
  rw [Int.cast_add,← H.cast_index,← H.cast_index,← H.cast_index,logValue_mul δ r ha hb]

theorem LogTests.nonnegative (a : K) (nz : a ≠ 0) (mem : a ∈ O) : 0 ≤ H.index a := by
  obtain ⟨n,h,_⟩ := H.on_ring ⟨a,mem⟩ nz
  have e : H.index a = n := (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
    ((H.cast_index a).symm.trans (h.trans (Int.cast_natCast n).symm))
  rw [e]
  omega

theorem LogTests.unit_of_zero (a : K) (nz : a ≠ 0) (mem : a ∈ O) (z : H.index a = 0) :
    IsUnit (⟨a,mem⟩ : O) := by
  obtain ⟨n,h,u⟩ := H.on_ring ⟨a,mem⟩ nz
  apply u
  apply Nat.cast_injective (R := ℂ)
  exact h.symm.trans (by rw [Nat.cast_zero]; simpa [z] using H.cast_index a)

theorem LogTests.regular_of_zero (a : K) (z : H.index a = 0) : a ∈ O := by
  by_cases nz : a = 0
  · exact nz.symm ▸ O.zero_mem
  rcases H.parameter.dichotomy a nz with h|h
  · exact h
  have e : H.index a⁻¹ = 0 := by
    apply (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
    rw [← H.cast_index,logValue_inv δ r nz,H.cast_index,z,Int.cast_zero,neg_zero]
  obtain ⟨b,hb⟩ := (H.unit_of_zero _ (inv_ne_zero nz) h e).exists_right_inv
  have eq : a⁻¹ * (b : K) = 1 := congrArg Subtype.val hb
  have ba := (inv_eq_of_mul_eq_one_right eq).symm
  rw [inv_inv] at ba
  exact ba ▸ b.property

end Ericksen.AppendixJ
