import AppendixJ.ZeroLayer

namespace Ericksen.AppendixJ
open IsLocalRing

variable {R B : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

omit [IsNoetherianRing R] [IsNoetherianRing B] in
/-- In the local integral model of an already cut section, suppose reduction at
a place is the quotient by its uniformizer and the local special fibre is
Artinian. The uniformizer then isolates the closed point of the total model. -/
theorem uniformizer_isolates_cut_model (f : R →+* B) (surj : Function.Surjective f)
    (π : R) (kernel : RingHom.ker f = Ideal.span {π}) [IsArtinianRing B] :
    (Ideal.span {π}).radical = maximalIdeal R := by
  have contracted : (maximalIdeal B).comap f = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f surj)
  have through : RingHom.ker f ≤ maximalIdeal R := contracted ▸
    (show RingHom.ker f ≤ (maximalIdeal B).comap f from fun z hz => by
      change f z ∈ maximalIdeal B
      simp [RingHom.mem_ker.mp hz])
  apply radical_eq_closed_point _ (kernel ▸ through)
  intro Q prime inc
  have sub : RingHom.ker f ≤ Q := kernel ▸ inc
  letI : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective surj sub
  have eq := congrArg (Ideal.comap f) (eq_maximalIdeal (Ideal.isMaximal_of_isPrime (Q.map f)))
  simpa [Ideal.comap_map_of_surjective f surj, sup_eq_left.mpr (show Ideal.comap f ⊥ ≤ Q from sub), contracted] using eq

omit [IsNoetherianRing B] in
/-- Every generization of this closed point away from the special fibre has
Artinian local ring. The proof uses the principal height bound on the total
model and allows nilpotents and vertical components. -/
theorem generic_cut_artinian_of_good_reduction (f : R →+* B) (surj : Function.Surjective f)
    (π : R) (kernel : RingHom.ker f = Ideal.span {π}) [IsArtinianRing B]
    (P : Ideal R) [hp : P.IsPrime] (away : π ∉ P) :
    IsArtinianRing (Localization.AtPrime P) := by
  have iso := uniformizer_isolates_cut_model f surj π kernel
  have through : π ∈ maximalIdeal R := iso ▸ Ideal.le_radical (Ideal.mem_span_singleton_self π)
  have proper := lt_of_le_of_ne (le_maximalIdeal hp.ne_top) (fun eq => away (eq.symm ▸ through))
  obtain ⟨n, nil⟩ := nilpotent_at_prime_below_principal_cut π iso P proper
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI : Ring.KrullDimLE 0 (Localization.AtPrime P) := Ring.KrullDimLE.mk₀ fun Q prime => by
    have incl : maximalIdeal (Localization.AtPrime P) ≤ Q :=
      Ideal.IsPrime.le_of_pow_le (n := n) (by rw [nil]; exact bot_le)
    exact (le_antisymm (le_maximalIdeal prime.ne_top) incl) ▸ inferInstance
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- Direct interface from a zero Hilbert layer over the residue field to
isolation on the characteristic-zero section. The rings, reduction map and
point lifting the chosen model must be provided for the specific pole. -/
theorem generic_cut_artinian_of_zero_layer (f : R →+* B) (surj : Function.Surjective f)
    (π : R) (kernel : RingHom.ker f = Ideal.span {π}) (n : ℕ)
    (layer : maximalIdeal B ^ n ≤ maximalIdeal B ^ (n+1))
    (P : Ideal R) [P.IsPrime] (away : π ∉ P) : IsArtinianRing (Localization.AtPrime P) := by
  have mnil := power_contained_of_zero_layer (⊥ : Ideal B) n (by simpa using layer)
  haveI : Ring.KrullDimLE 0 B := Ring.KrullDimLE.mk₀ fun Q prime => by
    have incl : maximalIdeal B ≤ Q := Ideal.IsPrime.le_of_pow_le (mnil.trans bot_le)
    exact (le_antisymm (le_maximalIdeal prime.ne_top) incl) ▸ inferInstance
  letI : IsArtinianRing B := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact generic_cut_artinian_of_good_reduction f surj π kernel P away

end Ericksen.AppendixJ
