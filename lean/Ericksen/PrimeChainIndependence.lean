import Ericksen.ClosureAngularDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Ericksen.Plane
noncomputable section
open Set Algebra MvPolynomial

/-- A nonzero element killed by a map from a domain extends an independent
family lifted from the image. The quotient need not be a field. -/
theorem independent_kernel_extension {K A B : Type} [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) {ι : Type} (v : ι → A)
    (ind : AlgebraicIndependent K (f ∘ v)) (z : A) (nz : z≠0) (kill : f z=0) :
    AlgebraicIndependent K (fun i : Option ι=>i.elim z v) := by
  apply ((ind.of_comp f).option_iff_transcendental z).mpr
  intro alg
  obtain ⟨a,_,b,nb,eq⟩:=alg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero nz)
  have vanish : f (b : A)=0 := by rw [←show z*a=(b : A) from eq,map_mul,kill,zero_mul]
  obtain ⟨p,hp⟩ : ∃ p : MvPolynomial ι K,aeval v p=(b:A) := by
    have inc : Algebra.adjoin K (Set.range v) ≤ (aeval v : MvPolynomial ι K →ₐ[K] A).range := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨X i,aeval_X v i⟩
    exact inc b.property
  have comp : aeval (f ∘ v)=f.comp (aeval v) := by ext i; simp
  have zero : p=0 := ind (by rw [comp,AlgHom.comp_apply,hp,vanish,map_zero])
  exact nb (Subtype.ext (by simpa [zero] using hp.symm))

/-- A strict chain of n prime inclusions supplies n algebraically independent
elements in the coordinate ring of its first prime. -/
theorem independent_of_prime_chain {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (n : ℕ) (P : Fin (n+1) → Ideal R) (pr : ∀ i,(P i).IsPrime) (mono : StrictMono P) :
    ∃ v : Fin n → R ⧸ P 0, AlgebraicIndependent K v := by
  induction n with
  | zero =>
    letI:=(pr 0)
    exact ⟨Fin.elim0,algebraicIndependent_empty_type_iff.mpr (algebraMap K _).injective⟩
  | succ n ih =>
    let P' : Fin (n+1) → Ideal R:=fun i=>P i.succ
    obtain ⟨v,hv⟩:=ih P' (fun i=>pr _) (mono.comp Fin.strictMono_succ)
    have lt : P 0<P' 0 := mono (show (0 : Fin (n+2)) < (0 : Fin (n+1)).succ from Nat.zero_lt_succ _)
    let f : (R ⧸ P 0) →ₐ[K] R ⧸ P' 0 :=
      ⟨Ideal.Quotient.factor lt.le,fun _=>rfl⟩
    have onto : Function.Surjective f := Ideal.Quotient.factor_surjective lt.le
    choose w hw using fun i=>onto (v i)
    obtain ⟨r,hr,hn⟩:=SetLike.exists_of_lt lt
    letI:=pr 0
    have ind : AlgebraicIndependent K (f ∘ w) := by rwa [show f ∘ w=v from funext hw]
    have h:=independent_kernel_extension f w ind (Ideal.Quotient.mk _ r)
      (fun h=>hn (Ideal.Quotient.eq_zero_iff_mem.mp h)) (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
    exact ⟨_,h.comp (finSuccEquiv' 0) (finSuccEquiv' 0).injective⟩

/-- Dimension bounded by transcendence degree on each minimal component,
including a reducible or empty affine locus. -/
theorem dimension_of_component_trdeg {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (J : Ideal R) (n : ℕ) (bound : ∀ I∈J.minimalPrimes,Algebra.trdeg K (R ⧸ I)≤n) :
    ringKrullDim (R ⧸ J)≤(n:WithBot ℕ∞) := by
  rw [ringKrullDim_quotient]
  apply iSup_le; intro l
  let P : Fin (l.length+1)→Ideal R:=fun i=>(l i).1.asIdeal
  have h:=independent_of_prime_chain (K:=K) l.length P (fun i=>(l i).1.isPrime) l.strictMono
  obtain ⟨v,hv⟩:=h
  obtain ⟨I,minI,le⟩:=Ideal.exists_minimalPrimes_le (J:=P 0) (show J≤P 0 from (l 0).2)
  let f : (R ⧸ I) →ₐ[K] (R ⧸ P 0) := ⟨Ideal.Quotient.factor le,fun _=>rfl⟩
  have cmp:=trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective le)
  have hn:=hv.cardinalMk_le_trdeg.trans (cmp.trans (bound I minI))
  have nat : l.length≤n := by simpa using hn
  exact_mod_cast nat

end
end Ericksen.Plane
