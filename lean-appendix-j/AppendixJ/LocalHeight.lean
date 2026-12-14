import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A cut supported only at the closed point has Artinian coordinate ring,
including when the section retains nilpotents. -/
theorem artinian_of_isolated_cut (I : Ideal R) (isolated : I.radical = maximalIdeal R) :
    IsArtinianRing (R ⧸ I) := by
  let f := Ideal.Quotient.mk I
  haveI : Ring.KrullDimLE 0 (R ⧸ I) := Ring.KrullDimLE.mk₀ fun P prime => by
    have h := prime.comap f
    have incl : I ≤ P.comap f := fun x hx => by
      change Ideal.Quotient.mk I x ∈ P
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    have eq : P.comap f = maximalIdeal R := le_antisymm (le_maximalIdeal h.ne_top)
      (isolated ▸ h.radical_le_iff.mpr incl)
    have mx : (P.comap f).IsMaximal := eq ▸ inferInstance
    have dich := Ideal.map_eq_top_or_isMaximal_of_surjective f Ideal.Quotient.mk_surjective mx
    rw [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective] at dich
    exact dich.resolve_left prime.ne_top
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- For a prime strictly below an isolated principal cut, the maximal ideal of
the localization at that prime is nilpotent. Descend the contracted powers in
the Artinian section, cancel the cut parameter there via localization, and
apply Nakayama first in the original ring and then at the prime. -/
theorem nilpotent_at_prime_below_principal_cut (x : R)
    (isolated : (Ideal.span {x}).radical = maximalIdeal R)
    (P : Ideal R) [hP : P.IsPrime] (proper : P < maximalIdeal R) :
    IsNilpotent (maximalIdeal (Localization.AtPrime P)) := by
  let I : Ideal R := Ideal.span {x}
  haveI : IsArtinianRing (R ⧸ I) := artinian_of_isolated_cut I isolated
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  let f := algebraMap R (Localization.AtPrime P)
  let Q := maximalIdeal (Localization.AtPrime P)
  let F (n : ℕ) := (Q ^ n).comap f
  let g := Ideal.Quotient.mk I
  have anti : Antitone F := fun _ _ h => Ideal.comap_mono (Ideal.pow_le_pow_right h)
  let chain : ℕ →o (Ideal (R ⧸ I))ᵒᵈ :=
    ⟨fun n => (F n).map g, fun _ _ h => Ideal.map_mono (anti h)⟩
  obtain ⟨n, stable⟩ := IsArtinian.monotone_stabilizes chain
  have step : (F n).map g = (F (n+1)).map g := stable _ (Nat.le_succ n)
  have outside : x ∉ P := fun hx => (not_le_of_gt proper)
    (isolated ▸ hP.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hx))
  obtain ⟨u, hu⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P x).mpr outside
  have jac : I ≤ Ideal.jacobson ⊥ := by
    rw [jacobson_eq_maximalIdeal _ bot_ne_top, ← isolated]
    exact Ideal.le_radical
  have incl : F n ≤ F (n+1) ⊔ I • F n := by
    intro z hz
    obtain ⟨w, hw, eq⟩ := (Ideal.mem_map_iff_of_surjective g Ideal.Quotient.mk_surjective).mp
      (step ▸ Ideal.mem_map_of_mem g hz)
    have diff : z-w ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change g (z-w) = 0
      rw [map_sub, eq, sub_self])
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp diff
    have hprod : f (x*b) ∈ Q^n := by
      rw [← hb]
      exact (F n).sub_mem hz (anti (Nat.le_succ n) hw)
    have unit_cancel : f b ∈ Q^n := by
      rw [map_mul, ← hu] at hprod
      simpa [← mul_assoc] using (Q^n).mul_mem_left (↑u⁻¹ : (Localization.AtPrime P)) hprod
    have xb : x*b ∈ I • F n := Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) unit_cancel
    exact (show z = w+x*b by rw [← hb]; abel) ▸ Submodule.add_mem_sup hw xb
  have back := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (F n)) jac incl
  have lift := Ideal.map_mono (f := f) back
  change ((Q^n).comap f).map f ≤ ((Q^(n+1)).comap f).map f at lift
  rw [IsLocalization.map_comap P.primeCompl (Localization.AtPrime P), IsLocalization.map_comap P.primeCompl (Localization.AtPrime P)] at lift
  have small : Q^n ≤ Q • Q^n := by simpa [pow_succ, mul_comm, smul_eq_mul] using lift
  have collapse := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot Q (Q^n)
    (IsNoetherian.noetherian _) small (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  exact ⟨n, collapse⟩

/-- The principal-cut case of the local height estimate in Appendix J.
Every nonmaximal prime is minimal. -/
theorem principal_cut_dimension (x : R) (isolated : (Ideal.span {x}).radical = maximalIdeal R) :
    ringKrullDim R ≤ 1 := by
  change Order.krullDim (PrimeSpectrum R) ≤ 1
  apply Order.krullDim_le_one_iff.mpr
  intro p
  rcases lt_or_eq_of_le (le_maximalIdeal p.isPrime.ne_top) with lt | eq
  · left
    have ⟨n, nil⟩ := nilpotent_at_prime_below_principal_cut x isolated p.asIdeal lt
    let A := Localization.AtPrime p.asIdeal
    have dim : ringKrullDim A ≤ 0 := by
      apply Order.krullDim_nonpos_iff_forall_isMax.mpr
      intro q
      have incl : maximalIdeal A ≤ q.asIdeal := Ideal.IsPrime.le_of_pow_le (n := n) (by rw [nil]; exact bot_le)
      exact PrimeSpectrum.isMax_iff.mpr ((le_antisymm (le_maximalIdeal q.isPrime.ne_top) incl) ▸ inferInstance)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal A, Ideal.height_eq_primeHeight] at dim
    exact PrimeSpectrum.isMin_iff.mpr (Ideal.primeHeight_eq_zero_iff.mp (by simpa using dim))
  · exact Or.inr (PrimeSpectrum.isMax_iff.mpr (eq ▸ inferInstance))

end Ericksen.AppendixJ
