import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

namespace Ericksen.AppendixJ

/-- Passing to a quotient cannot increase local dimension at the same
point. Contraction embeds the prime chains ending at that point. -/
theorem local_dimension_of_surjection {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (onto : Function.Surjective f) (Q : Ideal B) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) ≤
      ringKrullDim (Localization.AtPrime (Q.comap f)) := by
  let pull (p : PrimeSpectrum B) : PrimeSpectrum A := ⟨p.asIdeal.comap f, inferInstance⟩
  have order : StrictMono pull :=
    Monotone.strictMono_of_injective (fun _ _ le => Ideal.comap_mono le)
      (fun _ _ eq => PrimeSpectrum.ext_iff.mpr
        (Ideal.comap_injective_of_surjective f onto (congrArg PrimeSpectrum.asIdeal eq)))
  simp only [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    IsLocalization.AtPrime.ringKrullDim_eq_height (Q.comap f) (Localization.AtPrime (Q.comap f)),
    Ideal.height_eq_primeHeight]
  exact_mod_cast Order.height_le_height_apply_of_strictMono pull order ⟨Q,inferInstance⟩

/-- A point of an affine ring always has local dimension bounded by the
dimension of the whole ring, also on a reducible or nonreduced space. -/
theorem local_dimension_le_global {A : Type} [CommRing A] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) ≤ ringKrullDim A := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    Ideal.height_eq_primeHeight]
  exact Ideal.primeHeight_le_ringKrullDim

/-- A prime chain through Q lies on a single component through Q. Its
first prime selects that component. This also applies to nonreduced ideals. -/
theorem local_dimension_of_components_through {R : Type} [CommRing R] (J : Ideal R)
    (Q : Ideal (R ⧸ J)) [Q.IsPrime] (n : ℕ)
    (bound : ∀ I ∈ J.minimalPrimes, I ≤ Q.comap (Ideal.Quotient.mk J) →
      ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞)) :
    ringKrullDim (Localization.AtPrime Q) ≤ (n : WithBot ℕ∞) := by
  let A := Localization.AtPrime Q
  let e := IsLocalization.AtPrime.orderIsoOfPrime A Q
  let mk := Ideal.Quotient.mk J
  let pull := Ideal.orderEmbeddingOfSurjective mk Ideal.Quotient.mk_surjective
  apply iSup_le
  intro chain
  let p (i : Fin (chain.length+1)) := (e ⟨(chain i).asIdeal,(chain i).isPrime⟩).1
  let q (i : Fin (chain.length+1)) := (p i).comap mk
  have primes (i) : (q i).IsPrime := by
    haveI : (p i).IsPrime := (e ⟨(chain i).asIdeal,(chain i).isPrime⟩).2.1
    exact Ideal.comap_isPrime _ _
  have strict : StrictMono q := by
    intro i j hij
    apply pull.strictMono
    apply e.strictMono (a := ⟨(chain i).asIdeal,(chain i).isPrime⟩)
      (b := ⟨(chain j).asIdeal,(chain j).isPrime⟩)
    exact chain.strictMono hij
  have contains : J ≤ q 0 := fun r hr => by
    change mk r ∈ p 0
    rw [show mk r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact Ideal.zero_mem _
  haveI := primes 0
  obtain ⟨I,component,below⟩ := Ideal.exists_minimalPrimes_le contains
  have atPoint : I ≤ Q.comap mk :=
    below.trans (Ideal.comap_mono (e ⟨(chain 0).asIdeal,(chain 0).isPrime⟩).2.2)
  have small := bound I component atPoint
  rw [ringKrullDim_quotient] at small
  let lift (i : Fin (chain.length+1)) : PrimeSpectrum.zeroLocus (R := R) I :=
    ⟨⟨q i,primes i⟩,below.trans (strict.monotone (Fin.zero_le i))⟩
  let lifted : LTSeries (PrimeSpectrum.zeroLocus (R := R) I) :=
    ⟨chain.length,lift,fun i => strict (Fin.castSucc_lt_succ i)⟩
  exact (Order.LTSeries.length_le_krullDim lifted).trans small

end Ericksen.AppendixJ
