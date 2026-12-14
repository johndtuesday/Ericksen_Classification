import AppendixJ.LabelIncidence

namespace Ericksen.AppendixJ
open Algebra MvPolynomial
set_option maxHeartbeats 1500000

/-- An independent family of functions stays independent on some
minimal component. This argument also applies to a nonradical ideal. -/
theorem trdeg_from_minimal {R : Type} [CommRing R] [Algebra ℂ R] (W : Ideal R)
    (bound : ∀ I ∈ W.minimalPrimes, trdeg ℂ (R ⧸ I) ≤ 3) :
    trdeg ℂ (R ⧸ W) ≤ 3 := by
  apply ciSup_le'
  rintro ⟨s,ind⟩
  let g := aeval (fun i : s => (i : R ⧸ W)) (R := ℂ)
  have inj : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp ind
  letI : (⊥ : Ideal (MvPolynomial s ℂ)).IsPrime := Ideal.bot_prime
  obtain ⟨Q,_,prime,disjoint⟩ := Ideal.exists_ideal_comap_le_prime (f := g)
    (⊥ : Ideal (MvPolynomial s ℂ)) (⊥ : Ideal (R ⧸ W)) (Ideal.comap_bot_le_of_injective g inj)
  letI := prime
  let J := Q.comap (Ideal.Quotient.mk W)
  have h : W ≤ J := fun x hx => show Ideal.Quotient.mk W x ∈ Q by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q.zero_mem
  haveI : J.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨I,minI,le⟩ := Ideal.exists_minimalPrimes_le h
  let f := Ideal.Quotient.liftₐ W (Ideal.Quotient.mkₐ ℂ I)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (minI.1.2 hx))
  have vanish (y : R ⧸ W) (hy : f y = 0) : y ∈ Q := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact le (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I x = 0 from hy))
  have mono : Function.Injective (f.comp g) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => disjoint (vanish (g p) hp)
  have small := (trdeg_le_of_injective _ mono).trans (bound I minI)
  rw [MvPolynomial.trdeg_of_isDomain] at small
  simpa using small

end Ericksen.AppendixJ
