import AppendixJ.IntegralVolume

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (Δ : Fin m → Derivation ℂ K K) (Y : Matrix (Fin m) (Fin m) K)

variable {T R : Type} [CommRing T] [CommRing R] [Algebra T R]
  [Algebra T K] [Algebra R K] [IsScalarTower T R K]

/-- Differentials of regular fractions remain in the span after
localizing on the target. -/
theorem localized_rows (M : Submonoid T) [IsLocalization M R]
    (base : ∀ a : T, differentialRow Δ (algebraMap T K a) ∈ Submodule.span T (Set.range Y))
    (r : R) : differentialRow Δ (algebraMap R K r) ∈ Submodule.span R (Set.range Y) := by
  let D := rowOnRing Δ R
  let N := Submodule.span R (Set.range Y)
  have mem (a : T) : D (algebraMap T R a) ∈ N := rowOnRing_base Δ Y base a
  obtain ⟨⟨x,y⟩,h⟩ := IsLocalization.surj M r
  change r * algebraMap T R y = algebraMap T R x at h
  have hx : D (r * algebraMap T R y) ∈ N := by rw [h]; exact mem x
  rw [show D (r * algebraMap T R y) = _ from rowOnRing_mul Δ _ _] at hx
  have e := N.sub_mem hx (N.smul_mem r (mem y))
  rw [add_sub_cancel_left] at e
  obtain ⟨u,hu⟩ := (IsLocalization.map_units R y).exists_right_inv
  have a := N.smul_mem u e
  rw [← MulAction.mul_smul,mul_comm,hu,one_smul] at a
  exact a

section
variable {E : Type} [Field E] [IsDomain T] [UniqueFactorizationMonoid T]
  [Algebra T E] [IsFractionRing T E]

/-- Test one prime at a time. This argument also removes repeated
factors and units in a chosen denominator. -/
theorem cancel_denominators (x : E)
    (reg : ∀ f : T, Prime f → ∀ a b : T,
      algebraMap T E a * (algebraMap T E f * x) = algebraMap T E b → f ∣ b) :
    ∃ y : T, algebraMap T E y = x := by
  obtain ⟨b,d,nd,eq⟩ := IsFractionRing.div_surjective (A := T) x
  have ne := mem_nonZeroDivisors_iff_ne_zero.mp nd
  have h : ∃ b : T, algebraMap T E d * x = algebraMap T E b := by
    refine ⟨b,?_⟩
    rw [← eq,mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr ne)]
  clear eq nd b
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ne rfl).elim
  | h₂ d hd =>
    obtain ⟨u,hu⟩ := hd.exists_right_inv
    obtain ⟨b,hb⟩ := h
    refine ⟨u*b,?_⟩
    rw [map_mul,← hb,← mul_assoc,← map_mul,mul_comm u,hu,map_one,one_mul]
  | h₃ d f nd hf ih =>
    obtain ⟨b,hb⟩ := h
    rw [mul_comm f,map_mul,mul_assoc] at hb
    obtain ⟨c,rfl⟩ := reg f hf d b hb
    apply ih nd
    refine ⟨c,mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr hf.ne_zero) ?_⟩
    rw [map_mul] at hb
    rwa [mul_left_comm]
end

end Ericksen.AppendixJ
