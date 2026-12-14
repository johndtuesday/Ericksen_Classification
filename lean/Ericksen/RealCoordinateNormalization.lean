import Ericksen.AffineSurfaceTangent
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial

/-- Going up for finite strict chains, including their specified last contraction. -/
theorem integral_chain_lift {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S))
    (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S),q.length=p.length ∧
      q.last.asIdeal.comap (algebraMap R S)=p.last.asIdeal := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases zero : p.length=0
    · have ker : (⊥ : Ideal S).comap (algebraMap R S)≤p.last.asIdeal := by
        rw [← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le
      obtain ⟨Q,_,prime,eq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral p.last.asIdeal (⊥ : Ideal S) ker
      exact ⟨RelSeries.singleton _ ⟨Q,prime⟩,by simp [←hlen,zero],eq⟩
    · have shorter : p.eraseLast.length<n := by simp [←hlen]; omega
      obtain ⟨q,len,last⟩:=ih _ shorter p.eraseLast rfl
      have strict : p.eraseLast.last.asIdeal<p.last.asIdeal := p.eraseLast_last_rel_last zero
      have incl : q.last.asIdeal.comap (algebraMap R S)≤p.last.asIdeal := by rw [last]; exact strict.le
      obtain ⟨Q,le,prime,eq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p.last.asIdeal q.last.asIdeal incl
      have grow : q.last<(⟨Q,prime⟩ : PrimeSpectrum S) := by
        change q.last.asIdeal<Q
        apply lt_of_le_of_ne le
        intro same
        exact strict.ne (last.symm.trans ((congrArg (fun I : Ideal S=>I.comap (algebraMap R S))
          same).trans eq))
      exact ⟨q.snoc _ grow,by simp [len,←hlen]; omega,by simpa using eq⟩

/-- An injective integral extension cannot lower Krull dimension. -/
theorem integral_dimension_le {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (inj : Function.Injective f) (integral : f.IsIntegral) : ringKrullDim R≤ringKrullDim S := by
  letI:=f.toAlgebra
  letI : Algebra.IsIntegral R S:=⟨integral⟩
  apply iSup_le; intro p
  obtain ⟨q,len,_⟩:=integral_chain_lift (S:=S) inj p
  exact len ▸ Order.LTSeries.length_le_krullDim q

/-- Complexification of the original real point set in the same coordinate slots. -/
def complexImage (K : Set (AugmentedIndex → ℝ)) := (fun (x : AugmentedIndex → ℝ) i=>(x i : ℂ)) '' K

/-- Real coefficients induce an injection of the real coordinate ring
into the complex coordinate ring of the embedded point set. -/
def complexCoordinateMap (K : Set (AugmentedIndex → ℝ)) :
    (MvPolynomial AugmentedIndex ℝ ⧸ vanishingIdeal K) →+* (AugmentedRing ⧸ vanishingIdeal (complexImage K)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map Complex.ofRealHom)) (by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rintro _ ⟨x,hx,rfl⟩
    change eval (Complex.ofRealHom ∘ x) (MvPolynomial.map Complex.ofRealHom p)=0
    simpa [←eval₂_eq_eval_map,←eval₂_comp] using congrArg Complex.ofRealHom (hp x hx))

theorem complex_coordinate_injective (K : Set (AugmentedIndex → ℝ)) :
    Function.Injective (complexCoordinateMap K) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro a ha
  change complexCoordinateMap K a=0 at ha
  change a=0
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
  have h:=Ideal.Quotient.eq_zero_iff_mem.mp ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  apply Complex.ofReal_injective
  simpa [←eval₂_eq_eval_map,←eval₂_comp] using h _ (show (Complex.ofRealHom ∘ x)∈complexImage K from ⟨x,hx,rfl⟩)

theorem complex_coordinate_integral (K : Set (AugmentedIndex → ℝ)) : (complexCoordinateMap K).IsIntegral := by
  let R:=MvPolynomial AugmentedIndex ℝ ⧸ vanishingIdeal K
  let S:=AugmentedRing ⧸ vanishingIdeal (complexImage K)
  let f:=complexCoordinateMap K
  letI : Algebra R S:=f.toAlgebra
  intro s
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective s
  change IsIntegral R (Ideal.Quotient.mk _ p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    let φ : ℝ →+* R := (Ideal.Quotient.mk _).comp C
    let ψ : ℂ →+* S := (Ideal.Quotient.mk _).comp C
    apply IsIntegral.map_of_comp_eq (T:=R) φ ψ _ (Algebra.IsIntegral.isIntegral (R:=ℝ) c)
    ext t
    change Ideal.Quotient.mk _ (MvPolynomial.map Complex.ofRealHom (C t))=Ideal.Quotient.mk _ (C (t:ℂ))
    simp
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    apply hp.mul
    have h:=isIntegral_algebraMap (A:=S) (x:=Ideal.Quotient.mk (vanishingIdeal K) (X i))
    change IsIntegral R (Ideal.Quotient.mk _ (MvPolynomial.map Complex.ofRealHom (X i))) at h
    simpa using h

/-- Real Noether normalization controlled by the supplied complex dimension.
The real coordinate ring is integral over the displayed polynomial subalgebra. -/
theorem real_normalization_dimension (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2) :
    ∃ s : ℕ,s≤2 ∧ ∃ f : (MvPolynomial (Fin s) ℝ) →ₐ[ℝ] (MvPolynomial AugmentedIndex ℝ ⧸ vanishingIdeal K),
      Function.Injective f ∧ f.IsIntegral := by
  have proper : vanishingIdeal K≠⊤ := by
    intro e; obtain ⟨x,hx⟩:=ne
    have one : (1 : MvPolynomial AugmentedIndex ℝ)∈vanishingIdeal K := e ▸ trivial
    simpa using one x hx
  letI:=Ideal.Quotient.nontrivial proper
  obtain ⟨s,f,inj,int⟩:=exists_integral_inj_algHom_of_fg ℝ (MvPolynomial AugmentedIndex ℝ ⧸ vanishingIdeal K)
  have low:=ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=ℝ) (Fin s)
  have cmp:=(integral_dimension_le f.toRingHom inj int).trans
    ((integral_dimension_le _ (complex_coordinate_injective K) (complex_coordinate_integral K)).trans bound)
  have hs : (s : WithBot ℕ∞)≤2 := by simpa [ringKrullDim_eq_zero_of_field] using low.trans cmp
  exact ⟨s,by exact_mod_cast hs,f,inj,int⟩

end
end Ericksen.Plane
