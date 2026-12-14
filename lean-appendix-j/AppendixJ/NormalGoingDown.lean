import Mathlib.RingTheory.Invariant
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Ericksen.AppendixJ
open Algebra
open scoped Pointwise nonZeroDivisors

/-- Going up and conjugacy in an integral cover lift a smaller base
prime under the specified prime of the intermediate algebra. -/
theorem going_down_of_conjugate_primes (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [IsDomain R] [IsDomain S] [IsDomain T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [FaithfulSMul R T] [FaithfulSMul S T]
    [Algebra.IsIntegral R T] [Algebra.IsIntegral S T]
    (conjugate : ∀ P Q : Ideal T, P.IsPrime → Q.IsPrime → P.under R = Q.under R →
      ∃ g : T ≃ₐ[R] T, P.map g = Q) : Algebra.HasGoingDown R S := by
  constructor
  intro p hp Q hQ h
  obtain ⟨M,hM,overM⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := T) Q (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective S T)]; exact bot_le)
  obtain ⟨P,hP,overP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := T) p (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R T)]; exact bot_le)
  have endpt : M.under R = Q.under R := by
    rw [← Ideal.under_under (B := S)]
    exact congrArg (Ideal.under R) overM
  obtain ⟨N,le,hN,overN⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
    (Q.under R) P (overP.le.trans h.le)
  obtain ⟨g,hg⟩ := conjugate N M hN hM (overN.trans endpt.symm)
  have below : P.map g ≤ M := hg ▸ Ideal.map_mono le
  let P' := P.map g
  haveI : P'.IsPrime := Ideal.map_isPrime_of_equiv g
  refine ⟨P'.under S, overM ▸ Ideal.comap_mono below, Ideal.IsPrime.under S _, ⟨?_⟩⟩
  rw [Ideal.under_under]
  change p = (g • P).under R
  rw [Ideal.under_smul]
  exact overP.symm

/-- A finite integral domain over R has a finite extension of fraction
fields. The same finite spanning set works after taking fractions. -/
theorem finite_fraction_extension (R S K L : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [Algebra S L] [Algebra R L] [Algebra K L]
    [IsScalarTower R S L] [IsScalarTower R K L] [IsFractionRing S L] [IsFractionRing R K]
    [Module.Finite R S] [FaithfulSMul R L] : FiniteDimensional K L := by
  classical
  obtain ⟨n,b,span⟩ := Module.Finite.exists_fin (R := R) (M := S)
  have h := IsFractionRing.ideal_span_singleton_map_subset R (K := K) (L := L) (a := (1 : S))
    (FaithfulSMul.algebraMap_injective R L) (by rw [span]; exact Set.subset_univ _)
  constructor
  refine ⟨Finset.univ.image (fun i => algebraMap S L (b i)), ?_⟩
  apply top_unique
  intro z _
  have hz := h (show z ∈ Ideal.span {algebraMap S L 1} by simp)
  simpa [← Set.range_comp,Function.comp_def] using hz

/-- A finite domain over a normal characteristic-zero base satisfies
going down. Embed the domain in the integral closure in a finite normal
closure of its fraction field, then use conjugacy there. -/
theorem normal_finite_going_down (R S : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [CommRing S] [IsDomain S] [Algebra R S]
    [FaithfulSMul R S] [Module.Finite R S] : Algebra.HasGoingDown R S := by
  classical
  let K := FractionRing R
  let F := FractionRing S
  letI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (by
    rw [IsScalarTower.algebraMap_eq R S F]
    exact (IsFractionRing.injective S F).comp (FaithfulSMul.algebraMap_injective R S))
  letI : Algebra K F := FractionRing.liftAlgebra R F
  letI : IsScalarTower R K F := FractionRing.isScalarTower_liftAlgebra R F
  letI : FiniteDimensional K F := finite_fraction_extension R S K F
  let L := ↥(IntermediateField.normalClosure K F (AlgebraicClosure K))
  let e : F →ₐ[K] L := (normalClosure.algHomEquiv K F (AlgebraicClosure K)).symm IsAlgClosed.lift
  letI : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsGalois K L := {}
  let T := integralClosure R L
  let f : S →ₐ[R] L := (e.restrictScalars R).comp (IsScalarTower.toAlgHom R S F)
  let g : S →ₐ[R] T := f.codRestrict T (fun b => (Algebra.IsIntegral.isIntegral (R := R) b).map f)
  letI : Algebra S T := g.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  letI : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2
    (fun _ _ eq => (IsFractionRing.injective S F) (e.injective (congrArg Subtype.val eq)))
  letI : Algebra.IsIntegral S T := Algebra.IsIntegral.tower_top R
  letI : IsFractionRing T L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Finite (T ≃ₐ[R] T) := Finite.of_equiv _ (galRestrict R K L T).toEquiv
  letI : Algebra.IsInvariant R T (T ≃ₐ[R] T) := Algebra.isInvariant_of_isGalois' R K L T
  letI : FaithfulSMul R T := FaithfulSMul.of_field_isFractionRing R T K L
  apply going_down_of_conjugate_primes R S T
  intro P Q hP hQ eq
  obtain ⟨σ,hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R T (T ≃ₐ[R] T) P Q eq
  exact ⟨σ,hσ.symm⟩

end Ericksen.AppendixJ
