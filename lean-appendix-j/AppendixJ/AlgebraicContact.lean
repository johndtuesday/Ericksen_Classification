import AppendixJ.CylinderLine
import AppendixJ.TwoCutDimension
import Mathlib.RingTheory.Polynomial.Ideal

namespace Ericksen.AppendixJ
open IsLocalRing

/-- Evaluating two coordinate lists which agree modulo an ideal gives the
same residue for every polynomial in those coordinates. -/
theorem polynomial_readings_congr {ι k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (J : Ideal A) (x y : ι → A) (close : ∀ i, x i - y i ∈ J)
    (p : MvPolynomial ι k) : MvPolynomial.aeval x p - MvPolynomial.aeval y p ∈ J := by
  let f := Ideal.Quotient.mk J
  have eq : f.comp (MvPolynomial.aeval (R := k) x).toRingHom = f.comp (MvPolynomial.aeval (R := k) y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simpa [f] using (Ideal.Quotient.eq.mpr (close i))
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq p)

/-- A polynomial separating one point of a line from the component restricts
to a nonzero polynomial. On a local component its value at the mixing coordinate
lies in every ideal containing the transverse differences. -/
theorem separating_polynomial_on_line {ι : Type*} {A : Type*} [CommRing A] [Algebra ℂ A]
    (L : ι → Polynomial ℂ) (I : Ideal (MvPolynomial ι ℂ))
    (x : ι → A) (α : A) (J : Ideal A)
    (component : ∀ f ∈ I, MvPolynomial.aeval x f = 0)
    (normal : ∀ i, x i - Polynomial.aeval α (L i) ∈ J)
    (outside : ∃ b : ℂ, ∃ f ∈ I, MvPolynomial.eval (fun i => (L i).eval b) f ≠ 0) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval α p ∈ J := by
  obtain ⟨b,f,hf,sep⟩ := outside
  let res := MvPolynomial.eval₂Hom Polynomial.C L
  have equiv (u : A) : (Polynomial.aeval u).toRingHom.comp res =
      (MvPolynomial.aeval (fun i => Polynomial.aeval u (L i))).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [res]
  have atb : (Polynomial.evalRingHom b).comp res = MvPolynomial.eval (fun i => (L i).eval b) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [res]
  refine ⟨res f, fun zero => sep (by rw [← atb]; simp [zero]), ?_⟩
  have same := polynomial_readings_congr J x _ normal f
  rw [component f hf, zero_sub, J.neg_mem_iff] at same
  exact (DFunLike.congr_fun (equiv α) f).symm ▸ same

/-- Root multiplicity controls longitudinal contact. The factor remaining
after removing the full multiplicity is a unit in the local ring, since its
value at the center is a nonzero complex number. -/
theorem mixing_mem_radical {A : Type*} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (J : Ideal A) (α : A) (a : ℂ) (center : α - algebraMap ℂ A a ∈ maximalIdeal A)
    (p : Polynomial ℂ) (nz : p ≠ 0) (contact : Polynomial.aeval α p ∈ J) :
    α - algebraMap ℂ A a ∈ J.radical := by
  obtain ⟨q, fac, good⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p nz a
  have val : q.eval a ≠ 0 := fun h => good (Polynomial.dvd_iff_isRoot.mpr h)
  have unit : IsUnit (Polynomial.aeval α q) := by
    apply IsLocalRing.not_mem_maximalIdeal.mp
    intro bad
    let f := Ideal.Quotient.mk (maximalIdeal A)
    have eq : f.comp (Polynomial.aeval α).toRingHom =
        f.comp ((algebraMap ℂ A).comp (Polynomial.evalRingHom a)) := by
      apply Polynomial.ringHom_ext
      · intro c; simp
      · simpa [f] using (Ideal.Quotient.eq.mpr center)
    have atq := DFunLike.congr_fun eq q
    change f (Polynomial.aeval α q) = f (algebraMap ℂ A (q.eval a)) at atq
    have zero : f (Polynomial.aeval α q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr bad
    exact ((isUnit_iff_ne_zero.mpr val).map (f.comp (algebraMap ℂ A))).ne_zero (atq.symm.trans zero)
  refine ⟨p.rootMultiplicity a, ?_⟩
  rw [fac, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at contact
  obtain ⟨v,hv⟩ := unit
  rw [← hv] at contact
  simpa [mul_assoc] using J.mul_mem_right (↑v⁻¹ : A) contact

/-- Assembly on one component: if the transverse differences are in the
radical of the cuts and the centered coordinates generate the maximal ideal,
one ordinary point outside the component isolates the whole local section. -/
theorem cut_radical_of_line_contact {ι : Type*} {A : Type*} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (K : Ideal A) (through : K ≤ maximalIdeal A)
    (L : ι → Polynomial ℂ) (I : Ideal (MvPolynomial ι ℂ)) (x : ι → A) (α : A) (a : ℂ)
    (center : α - algebraMap ℂ A a ∈ maximalIdeal A)
    (coordinates : maximalIdeal A ≤ Ideal.span (Set.range (fun i => x i - algebraMap ℂ A ((L i).eval a))))
    (component : ∀ f ∈ I, MvPolynomial.aeval x f = 0)
    (normal : ∀ i, x i - Polynomial.aeval α (L i) ∈ K.radical)
    (outside : ∃ b : ℂ, ∃ f ∈ I, MvPolynomial.eval (fun i => (L i).eval b) f ≠ 0) :
    K.radical = maximalIdeal A := by
  obtain ⟨p,nz,hp⟩ := separating_polynomial_on_line L I x α K.radical component normal outside
  have angle := mixing_mem_radical K.radical α a center p nz hp
  rw [Ideal.radical_idem] at angle
  let f := Ideal.Quotient.mk K.radical
  have line : f.comp (Polynomial.aeval α).toRingHom =
      f.comp ((algebraMap ℂ A).comp (Polynomial.evalRingHom a)) := by
    apply Polynomial.ringHom_ext
    · intro r; simp
    · simpa [f] using (Ideal.Quotient.eq.mpr angle)
  apply le_antisymm ((inferInstance : (maximalIdeal A).IsPrime).radical_le_iff.mpr through)
  apply coordinates.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have shift := Ideal.Quotient.eq.mp (DFunLike.congr_fun line (L i))
  simpa using K.radical.add_mem (normal i) shift

end Ericksen.AppendixJ
