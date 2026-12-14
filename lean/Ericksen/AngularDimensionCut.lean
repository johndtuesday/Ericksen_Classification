import Ericksen.WeightedAngularComponent

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Set

/-- A prime chain above K extends downward by one above J whenever K
contains an element avoiding every minimal prime of J. This also handles
empty sections, reducible loci and nonreduced ideals. -/
theorem dimension_cut_of_avoiding_minimal {R : Type*} [CommRing R] (J K : Ideal R)
    (incl : J≤K) (h : R) (member : h∈K) (avoids : ∀ I∈J.minimalPrimes,h∉I)
    (n : ℕ) (bound : ringKrullDim (R ⧸ J)≤((n+1:ℕ):WithBot ℕ∞)) :
    ringKrullDim (R ⧸ K)≤(n:WithBot ℕ∞) := by
  rw [ringKrullDim_quotient] at bound ⊢
  apply iSup_le
  intro l
  let embed : PrimeSpectrum.zeroLocus (R:=R) K → PrimeSpectrum.zeroLocus (R:=R) J :=
    fun z=>⟨z.1,PrimeSpectrum.zeroLocus_anti_mono_ideal incl z.2⟩
  have mono : StrictMono embed := fun _ _ h=>h
  let head:=l.head.1.asIdeal
  have topLe : K≤head := l.head.2
  obtain ⟨I,minI,below⟩:=Ideal.exists_minimalPrimes_le (incl.trans topLe)
  let p : PrimeSpectrum.zeroLocus (R:=R) J:=⟨⟨I,minI.1.1⟩,minI.1.2⟩
  have lt : p < (l.map embed mono).head := by
    change I<head
    exact lt_of_le_of_ne below (fun eq=>avoids I minI (eq ▸ topLe member))
  have length:=(Order.LTSeries.length_le_krullDim ((l.map embed mono).cons p lt)).trans bound
  have len : ((l.length+1:ℕ):WithBot ℕ∞)≤((n+1:ℕ):WithBot ℕ∞) := by simpa using length
  have hn : l.length+1≤n+1 := by exact_mod_cast len
  exact_mod_cast Nat.le_of_succ_le_succ hn

/-- On a weighted orbit-stable complex pre-level locus of dimension at most
three, imposing the actual nonzero angular polynomial cuts the dimension
of the full closed section to at most two. -/
theorem angular_level_dimension_two (J : Ideal AugmentedRing) (stable : orbitStable J)
    (G : ℂ) (nz : G≠0) (dim : ringKrullDim (AugmentedRing ⧸ J)≤3) :
    ringKrullDim (AugmentedRing ⧸ (J ⊔ Ideal.span {angularPolynomial-C G}))≤2 := by
  apply dimension_cut_of_avoiding_minimal J _ le_sup_left (angularPolynomial-C G)
    ((le_sup_right : Ideal.span {angularPolynomial-C G}≤J ⊔ Ideal.span {angularPolynomial-C G}) (Ideal.subset_span (Set.mem_singleton _))) (fun I h=>angular_level_avoids_component stable h G nz) 2
  exact dim

end
end Ericksen.Plane
