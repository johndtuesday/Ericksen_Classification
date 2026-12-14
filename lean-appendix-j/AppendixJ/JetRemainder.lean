import AppendixJ.OrdinaryLocalRing

namespace Ericksen.AppendixJ
open MvPolynomial

/-- The error allowed when retaining degree d along the moving line. Higher
normal degree is unrestricted. At degree d, coefficients may vary by elements
of the maximal ideal, including the longitudinal displacement. -/
noncomputable def jetError {R : Type*} [CommRing R] (m : Ideal R) (n d : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  let V := Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) R))
  V^(d+1) ⊔ m.map C * V^d

/-- Evaluating a discarded Taylor term gives m J^d. Vanishing of lower-order
terms is required before specializing the mixing angle. -/
theorem jetError_eval {R : Type*} [CommRing R] {n d : ℕ}
    (y : Fin n → R) (J : Ideal R) {m : Ideal R} (normal : ∀ i, y i ∈ J) (centered : J ≤ m)
    {p : MvPolynomial (Fin n) R} (error : p ∈ jetError m n d) : eval y p ∈ m * J^d := by
  let V := Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) R))
  let f := eval y
  have varBound : V.map f ≤ J := Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    simpa [f,Ideal.mem_comap] using normal i))
  have scalars : (m.map (C : R →+* MvPolynomial (Fin n) R)).map f ≤ m := by
    rw [Ideal.map_map]
    have id : f.comp C = RingHom.id R := by ext; simp [f]
    rw [id,Ideal.map_id]
  have contain : (jetError m n d).map f ≤ m * J^d := by
    change (V^(d+1) ⊔ m.map C * V^d).map f ≤ _
    rw [Ideal.map_sup,Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,pow_succ']
    exact sup_le (mul_le_mul' (varBound.trans centered) (pow_le_pow_left' varBound d))
      (mul_le_mul' scalars (pow_le_pow_left' varBound d))
  exact contain (Ideal.mem_map_of_mem f error)

/-- The pivot residual controls the error in the solved graph modulo J³.
Any polynomial consequence of the exact equations then vanishes on the
corrected graph to that order. The free inputs need no correction. -/
theorem necessary_row_on_pivot_graph {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    {k n : ℕ} (J : Ideal R) (M : Matrix (Fin k) (Fin k) R) (pivot : IsUnit M.det)
    (exactSlots graph : Fin k → R) (free : Fin n → R)
    (pivotError : ∀ i, M.mulVec (exactSlots - graph) i ∈ J^3)
    (p : MvPolynomial (Fin k ⊕ Fin n) S)
    (vanishes : aeval (Sum.elim exactSlots free) p = 0) :
    aeval (Sum.elim graph free) p ∈ J^3 := by
  have close := pivot_readings_mem (J^3) M pivot (exactSlots - graph) pivotError
  have diff := polynomial_readings_congr (J^3) (Sum.elim exactSlots free)
    (Sum.elim graph free) (by
      rintro (i | i)
      · exact close i
      · simp) p
  simpa only [vanishes, zero_sub, Submodule.neg_mem_iff] using diff

/-- A corrected residual polynomial that vanishes modulo J³ gives the
required quadratic row once its joint Taylor error is accounted for. -/
theorem quadratic_row_from_jet {R : Type*} [CommRing R] [Algebra ℂ R]
    {n : ℕ} (y : Fin n → R) (J : Ideal R) {m : Ideal R} (normal : ∀ i, y i ∈ J) (centered : J ≤ m)
    (P : MvPolynomial (Fin n) R) (Q : MvPolynomial (Fin n) ℂ)
    (necessary : eval y P ∈ J^3)
    (correction : P - MvPolynomial.map (algebraMap ℂ R) Q ∈ jetError m n 2) :
    aeval y Q ∈ m * J^2 := by
  have err := jetError_eval y J normal centered correction
  have cubic : J^3 ≤ m * J^2 := by
    rw [show (3 : ℕ) = 2+1 from rfl,pow_succ']
    exact mul_le_mul' centered le_rfl
  have h := (m * J^2).sub_mem (cubic necessary) err
  simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h

end Ericksen.AppendixJ
