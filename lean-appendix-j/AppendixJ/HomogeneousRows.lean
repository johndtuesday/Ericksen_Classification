import AppendixJ.NormalFiltration
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Ericksen.AppendixJ
open MvPolynomial IsLocalRing

/-- Scaling all normal variables homogenizes a row term by term, also over a
coefficient ring with nilpotents. -/
theorem homogeneous_row_scale {k A : Type*} [CommSemiring k] [CommSemiring A]
    {n d : ℕ} (p : MvPolynomial (Fin n) k) (hom : p.IsHomogeneous d)
    (c : k →+* A) (y : Fin n → A) (t : A) :
    eval₂Hom c (fun i => t*y i) p = t^d * eval₂Hom c y p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have deg := hom (mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i (e : ℕ) => e • (1 : Fin n → ℕ) i) (fun _ => zero_nsmul _)] at deg
  simp only [Pi.one_apply,nsmul_eq_mul,Nat.cast_id,mul_one] at deg
  rw [eval₂Hom_monomial,eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,deg]
  ac_rfl

/-- The isolated central system forces every coordinate into the radical of
the row ideal over the complex numbers. -/
theorem normal_coordinates_in_radical {n : ℕ} (rows : Set (MvPolynomial (Fin n) ℂ))
    (noDirection : ∀ v : Fin n → ℂ, (∀ p ∈ rows, eval v p = 0) → v = 0) :
    ∀ i : Fin n, X i ∈ (Ideal.span rows).radical := by
  intro i
  rw [← vanishingIdeal_zeroLocus_eq_radical]
  intro v hv
  have zero := noDirection v (fun p hp => hv p (Ideal.subset_span hp))
  simp [zero]

/-- Algebraic normal isolation in the already cut local ring. A degree-d
row is allowed an error in m J^d, including arbitrary multiples of J^(d+1)
when J lies in m. The rows can have different degrees. -/
theorem normal_nilpotent_of_homogeneous_rows {R : Type*} [CommRing R] [Algebra ℂ R]
    [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} (y : Fin n → R) (J : Ideal R)
    (generate : Ideal.span (Set.range y) = J) (rows : Set (MvPolynomial (Fin n) ℂ))
    (jets : ∀ p ∈ rows, ∃ d : ℕ, p.IsHomogeneous d ∧ aeval y p ∈ maximalIdeal R * J^d)
    (noDirection : ∀ v : Fin n → ℂ, (∀ p ∈ rows, eval v p = 0) → v = 0) :
    IsNilpotent J := by
  let u (i : Fin n) := normalLift J 1 (y i)
    (by rw [pow_one, ← generate]; exact Ideal.subset_span ⟨i,rfl⟩)
  let c := (algebraMap R (reesAlgebra J)).comp (algebraMap ℂ R)
  let f := eval₂Hom c u
  have lift (p : MvPolynomial (Fin n) ℂ) (d : ℕ) (hom : p.IsHomogeneous d) :
      (f p).val = Polynomial.monomial d (aeval y p) := by
    let coeff := Polynomial.C.comp (algebraMap ℂ R)
    let inclusion := (reesAlgebra J).val.toRingHom
    have a : inclusion.comp f = eval₂Hom coeff (fun i => Polynomial.X * Polynomial.C (y i)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [inclusion,f,c,coeff]
      · intro i
        simp only [RingHom.comp_apply,f,eval₂Hom_X']
        change Polynomial.monomial 1 (y i) = Polynomial.X * Polynomial.C (y i)
        rw [← Polynomial.C_mul_X_pow_eq_monomial,pow_one,mul_comm]

    have b : Polynomial.C.comp (aeval y).toRingHom = eval₂Hom coeff (fun i => Polynomial.C (y i)) := by
      ext <;> simp [coeff]
    calc
      _ = eval₂Hom coeff (fun i => Polynomial.X * Polynomial.C (y i)) p := DFunLike.congr_fun a p
      _ = Polynomial.X^d * eval₂Hom coeff (fun i => Polynomial.C (y i)) p :=
        homogeneous_row_scale p hom coeff _ _
      _ = _ := by rw [← b, ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]; rfl
  have rowsIn : Ideal.span rows ≤ (normalErrorIdeal J (maximalIdeal R)).comap f := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨d,hom,err⟩ := jets p hp
    have ord : aeval y p ∈ J^d := Ideal.mul_le_left err
    have eq : f p = normalLift J d _ ord := Subtype.ext (lift p d hom)
    change f p ∈ normalErrorIdeal J (maximalIdeal R)
    exact eq ▸ (normalLift_mem_error ord).mpr err
  apply normal_nilpotent_of_initial_radical y J generate
  intro i
  have hz := Ideal.radical_mono rowsIn (normal_coordinates_in_radical rows noDirection i)
  rw [← Ideal.comap_radical] at hz
  simpa only [f,eval₂Hom_X',u] using (show f (X i) ∈ (normalErrorIdeal J (maximalIdeal R)).radical from hz)

end Ericksen.AppendixJ
