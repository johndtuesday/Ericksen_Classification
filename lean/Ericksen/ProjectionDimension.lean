import Ericksen.ProjectionCharts
import Ericksen.PrimeChainIndependence
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Algebra Local Frame

/-- A polynomial nonzero everywhere on a point set avoids every minimal
prime of its vanishing ideal. This includes nonclosed point sets. -/
theorem chart_denominator_avoids {T : Set (AugmentedIndex → ℂ)} {P : Ideal AugmentedRing}
    (component : P∈(vanishingIdeal T).minimalPrimes) {q : AugmentedRing}
    (nonzero : ∀ x∈T,eval x q≠0) : q∉P := by
  intro h
  obtain ⟨b,nb,hb⟩:=Ideal.exists_mul_mem_of_mem_minimalPrimes component h
  apply nb; intro x hx
  exact (mul_eq_zero.mp (by simpa only [map_mul] using hb x hx)).resolve_left (nonzero x hx)

/-- A square equation with nonzero leading coefficient certifies
algebraicity over the state subalgebra, without inverting the coefficient. -/
theorem algebraic_of_weighted_square {A : Type} [CommRing A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) (a b : B) (x : A) (nz : a≠0) (eq : (a:A)*x^2=b) :
    IsAlgebraic B x := by
  refine ⟨Polynomial.C a * Polynomial.X^2 - Polynomial.C b,?_,?_⟩
  · intro zero
    have h:=congrArg (fun p : Polynomial B=>p.coeff 2) zero
    apply nz
    simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using h
  · simpa [sub_eq_zero] using eq

/-- The state subalgebra on a component of a row chart is an image
of the original compatible-state coordinate ring. -/
theorem chart_state_trdeg (d : V) (G : ℂ) (p : Fin 17 × Fin 17) (P : Ideal AugmentedRing)
    (le : vanishingIdeal (projectionChart d G p)≤P) (bound : DimensionBound d) :
    trdeg ℂ (((Ideal.Quotient.mkₐ ℂ P).comp (rename Sum.inl)).range)≤3 := by
  let F:=(Ideal.Quotient.mkₐ ℂ P).comp (rename (R:=ℂ) (Sum.inl : Fin 17 → AugmentedIndex))
  have kill (a) (ha : a∈paperIdeal d) : F.rangeRestrict a=0 := by
    apply Subtype.ext
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply le; intro x hx
    change eval x (rename Sum.inl a)=0
    rw [eval_rename]; exact hx.1.1 a ha
  let f:=Ideal.Quotient.liftₐ (paperIdeal d) F.rangeRestrict kill
  have onto : Function.Surjective f := by
    rintro ⟨y,a,rfl⟩
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  exact (trdeg_le_of_surjective f onto).trans bound

/-- All three velocity coordinates are algebraic over the state coordinates
on every minimal component of one row chart. -/
theorem chart_component_trdeg (d : V) (G : ℂ) (p : Fin 17 × Fin 17) (P : Ideal AugmentedRing)
    (component : P∈(vanishingIdeal (projectionChart d G p)).minimalPrimes)
    (bound : DimensionBound d) : trdeg ℂ (AugmentedRing ⧸ P)≤3 := by
  letI : P.IsPrime:=component.1.1
  let Q:=AugmentedRing ⧸ P
  let q:=Ideal.Quotient.mkₐ ℂ P
  let F:=q.comp (rename (R:=ℂ) (Sum.inl : Fin 17 → AugmentedIndex))
  let B:=F.range
  let D:=normalSquare d p
  have dn : F D≠0 := by
    intro zero
    exact chart_denominator_avoids component (q:=rename Sum.inl D)
      (fun x hx=>by rw [eval_rename]; exact hx.2) (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have coord (i : AugmentedIndex) : IsAlgebraic B (q (X i)) := by
    cases i with
    | inl j =>
      have alg:=isAlgebraic_algebraMap (A:=Q) (F.rangeRestrict (X j))
      change IsAlgebraic B (q (rename Sum.inl (X j))) at alg
      simpa using alg
    | inr j =>
      let N:=rowNormal d p j
      let b:=C G*N^2
      apply algebraic_of_weighted_square B (F.rangeRestrict D) (F.rangeRestrict b)
      · intro h; exact dn (congrArg Subtype.val h)
      · change q (rename Sum.inl D)*q (X (.inr j))^2 = q (rename Sum.inl b)
        rw [←map_pow,←map_mul,←sub_eq_zero,←map_sub]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply component.1.2
        intro x hx
        simpa [b,N,D,eval_rename,sub_eq_zero] using chart_velocity_square d G p x hx j
  letI : Algebra.IsAlgebraic B Q := by
    constructor
    intro z
    obtain ⟨v,rfl⟩:=Ideal.Quotient.mkₐ_surjective ℂ P z
    change q v∈Subalgebra.algebraicClosure B Q
    induction v using MvPolynomial.induction_on with
    | C c =>
      have mem:=(Subalgebra.algebraicClosure B Q).algebraMap_mem (F.rangeRestrict (C c))
      change q (rename Sum.inl (C c))∈Subalgebra.algebraicClosure B Q at mem
      simpa using mem
    | add a b ha hb => exact (map_add q a b) ▸ (Subalgebra.add_mem _ ha hb)
    | mul_X a i ha => exact (map_mul q a (X i)) ▸ (Subalgebra.mul_mem _ ha (coord i))
  letI : FaithfulSMul ℂ B := (faithfulSMul_iff_algebraMap_injective ℂ B).mpr (algebraMap ℂ B).injective
  letI : FaithfulSMul B Q := (faithfulSMul_iff_algebraMap_injective B Q).mpr Subtype.val_injective
  have tower:=trdeg_add_eq (A:=Q) ℂ B
  rw [trdeg_eq_zero (R:=B) (A:=Q),add_zero] at tower
  exact tower ▸ chart_state_trdeg d G p P component.1.2 bound

/-- A prime over a finite union contains the vanishing ideal of one member.
The point sets need not be closed or equidimensional. -/
theorem prime_contains_chart {ι : Type} [Fintype ι] (T : ι → Set (AugmentedIndex → ℂ))
    (P : Ideal AugmentedRing) [P.IsPrime] (le : vanishingIdeal (⋃ i,T i)≤P) :
    ∃ i,vanishingIdeal (T i)≤P := by
  classical
  by_contra! h
  choose q hq hn using fun i=>SetLike.not_le_iff_exists.mp (h i)
  have prod : ∏ i,q i ∈ P := by
    apply le
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hq i x hi)
  obtain ⟨i,_,hi⟩:=Ideal.IsPrime.prod_mem_iff.mp prod
  exact hn i hi

/-- The §H.7.2 rank-two augmented pre-level bound follows from the
original 17-variable state bound at each nonzero prescribed squared length. -/
theorem rank_two_projection_dimension (d : V) (G : ℂ) (nz : G≠0) (bound : DimensionBound d) :
    ringKrullDim (AugmentedRing ⧸ vanishingIdeal (rankTwoPrelevel d G))≤3 := by
  apply dimension_of_component_trdeg (K:=ℂ) _ 3
  intro P component
  letI : P.IsPrime:=component.1.1
  have le:=component.1.2
  rw [prelevel_chart_cover d G nz] at le
  obtain ⟨p,hp⟩:=prime_contains_chart _ P le
  obtain ⟨I,hI,incl⟩:=Ideal.exists_minimalPrimes_le hp
  let f : (AugmentedRing ⧸ I) →ₐ[ℂ] (AugmentedRing ⧸ P):=⟨Ideal.Quotient.factor incl,fun _=>rfl⟩
  exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective incl)).trans
    (chart_component_trdeg d G p I hI bound)

end
end Ericksen.Plane
