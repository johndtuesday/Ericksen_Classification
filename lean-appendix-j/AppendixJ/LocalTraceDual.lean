import AppendixJ.PrimeDenominators

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)

theorem FiniteBracketMap.dual_clear (p : J) {z : K} (d : chartBase π.t p)
    (hd : algebraMap π.E K (d : π.E) * z ∈ (G.normalizedMap π.f p).range)
    {b : K} (hb : b ∈ (G.normalizedMap π.f p).range) :
    (d : π.E) * Algebra.trace π.E K (b*z) ∈ chartBase π.t p := by
  have h := π.ring_in_dual p hd b hb
  rw [mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul] at h
  exact h

/-- Local regularity of the pairing at a single prime of the target.
The multiplier may depend on both the prime and the pair. -/
def FiniteBracketMap.regularPair (p : J) (z b : K) (f : chartBase π.t p) : Prop :=
  ∃ a : chartBase π.t p, ¬ f ∣ a ∧ (a : π.E) * Algebra.trace π.E K (b*z) ∈ chartBase π.t p

theorem FiniteBracketMap.pair_away (p : J) {z : K} (d : chartBase π.t p)
    (hd : algebraMap π.E K (d : π.E) * z ∈ (G.normalizedMap π.f p).range)
    {b : K} (hb : b ∈ (G.normalizedMap π.f p).range) {f : chartBase π.t p}
    (away : ¬ f ∣ d) : π.regularPair p z b f :=
  ⟨d,away,π.dual_clear p d hd hb⟩

theorem FiniteBracketMap.pair_of_trace (p : J) {z b : K}
    (h : Algebra.trace π.E K (b*z) ∈ chartBase π.t p) {f : chartBase π.t p}
    (hf : Prime f) : π.regularPair p z b f :=
  ⟨1,fun e => hf.not_unit (isUnit_of_dvd_one e),by rwa [Subalgebra.coe_one,one_mul]⟩

/-- For one coefficient z the same finite set of possible poles
suffices for all multipliers b, including at repeated factors. -/
theorem FiniteBracketMap.pair_places (p : J) (z : K) (d : chartBase π.t p)
    (nd : d ≠ 0) (hd : algebraMap π.E K (d : π.E) * z ∈ (G.normalizedMap π.f p).range) :
    ∃ bad : Finset (chartBase π.t p), (∀ f ∈ bad, Prime f ∧ f ∣ d) ∧
      ∀ b ∈ (G.normalizedMap π.f p).range,
        Algebra.trace π.E K (b*z) ∈ chartBase π.t p ↔
          ∀ f ∈ bad, π.regularPair p z b f := by
  let e := (chartVars_independent π.independent π.generate p).aevalEquiv
  letI : UniqueFactorizationMonoid (chartBase π.t p) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  obtain ⟨bad,hbad,loc⟩ := denominator_places (chartBase π.t p) d nd
  refine ⟨bad,hbad,fun b hb => ⟨fun h f hf => π.pair_of_trace p h (hbad f hf).1,?_⟩⟩
  exact loc _ (π.dual_clear p d hd hb)

end Ericksen.AppendixJ
