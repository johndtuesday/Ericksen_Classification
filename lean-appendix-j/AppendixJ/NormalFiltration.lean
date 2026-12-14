import AppendixJ.CertifiedNormals
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

namespace Ericksen.AppendixJ
open IsLocalRing Polynomial

variable {R : Type*} [CommRing R]

/-- Homogeneous lift of an order-d transverse term to the Rees algebra. -/
noncomputable def normalLift (J : Ideal R) (d : ℕ) (x : R) (hx : x ∈ J^d) : reesAlgebra J :=
  ⟨Polynomial.monomial d x, reesAlgebra.monomial_mem.mpr hx⟩

/-- In the special fibre of the normal filtration a coefficient of degree d
is read modulo m J^d, where m is the maximal ideal of the whole local ring.
The parameter along the cylinder is therefore still allowed to move. -/
def normalErrorIdeal (J m : Ideal R) : Ideal (reesAlgebra J) where
  carrier := {p | ∀ d, p.val.coeff d ∈ m * J^d}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq d
    exact (coeff_add p.val q.val d) ▸ (m * J^d).add_mem (hp d) (hq d)
  smul_mem' := by
    intro p q hq d
    change (p.val*q.val).coeff d ∈ m * J^d
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨a,b⟩ hab
    rw [← Finset.mem_antidiagonal.mp hab, pow_add, ← mul_assoc, mul_comm m, mul_assoc,
      mul_comm (J^a) (m * J^b)]
    simpa [mul_comm] using Ideal.mul_mem_mul (hq b) (p.property a)

/-- For a single homogeneous term the coefficient test is exact. -/
theorem normalLift_mem_error {J m : Ideal R} {d : ℕ} {x : R} (hx : x ∈ J^d) :
    normalLift J d x hx ∈ normalErrorIdeal J m ↔ x ∈ m * J^d := by
  constructor
  · intro h
    simpa [normalLift] using h d
  · intro h k
    change (Polynomial.monomial d x).coeff k ∈ m * J^k
    by_cases eq : d = k
    · subst k; simpa using h
    · simp [coeff_monomial,eq]

/-- Raise generators of an ideal J to degree one. Every coefficient in J^d
then lifts to the d-th power of the generated ideal in the Rees algebra. -/
theorem normalLift_mem_power {J : Ideal R} {H : Ideal (reesAlgebra J)}
    (first : ∀ x (hx : x ∈ J), normalLift J 1 x (by simpa using hx) ∈ H)
    (d : ℕ) (x : R) (hx : x ∈ J^d) : normalLift J d x hx ∈ H^d := by
  have liftPow (k : ℕ) : ∀ z ∈ J^k, ∃ p ∈ H^k, p.val = Polynomial.monomial k z := by
    induction k with
    | zero =>
      intro z hz
      exact ⟨normalLift J 0 z hz, by simp, rfl⟩
    | succ k ih =>
      intro z hz
      rw [pow_succ'] at hz
      apply Submodule.smul_induction_on (p := fun z => ∃ p ∈ H^(k+1), p.val = Polynomial.monomial (k+1) z) hz
      · intro a ha b hb
        obtain ⟨q,hq,eq⟩ := ih b hb
        refine ⟨normalLift J 1 a (by simpa using ha) * q, ?_, ?_⟩
        · rw [pow_succ']; exact Ideal.mul_mem_mul (first a ha) hq
        · change Polynomial.monomial 1 a * q.val = _
          rw [eq, monomial_mul_monomial, Nat.add_comm 1 k]
          rfl
      · rintro a b ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
        exact ⟨p+q, (H^_).add_mem hp hq, by simp [ep,eq,monomial_add]⟩
  obtain ⟨p,hp,eq⟩ := liftPow d x hx
  exact (show p = normalLift J d x hx from Subtype.ext eq) ▸ hp

/-- Degree-one testing on specified generators extends to their ideal.
The proof uses the degree-zero copy of R for multiplication by coefficients. -/
theorem normalLift_on_span {ι : Type*} (y : ι → R) (J : Ideal R)
    (generate : Ideal.span (Set.range y) = J) (H : Ideal (reesAlgebra J))
    (gens : ∀ i, normalLift J 1 (y i) (by rw [pow_one, ← generate]; exact Ideal.subset_span ⟨i,rfl⟩) ∈ H)
    (x : R) (hx : x ∈ J) : normalLift J 1 x (by simpa using hx) ∈ H := by
  have carry : ∀ z ∈ Ideal.span (Set.range y), ∃ p ∈ H, p.val = Polynomial.monomial 1 z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ⟨_,gens i,rfl⟩
    | zero => exact ⟨0,H.zero_mem,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p,hp,ep⟩ := ha
      obtain ⟨q,hq,eq⟩ := hb
      exact ⟨p+q, H.add_mem hp hq, by simp [ep,eq,monomial_add]⟩
    | smul r x _ ih =>
      obtain ⟨p,hp,ep⟩ := ih
      refine ⟨algebraMap R (reesAlgebra J) r * p, H.mul_mem_left _ hp, ?_⟩
      change Polynomial.C r * p.val = _
      rw [ep, C_mul_monomial]; rfl
  obtain ⟨p,hp,eq⟩ := carry x (generate.symm ▸ hx)
  exact (show p = normalLift J 1 x _ from Subtype.ext eq) ▸ hp

/-- If the degree-one normal readings lie in the radical of the error ideal,
the entire normal ideal is nilpotent in the cut ring. Nakayama is used only
after controlling the full power J^d, including all mixed monomials. -/
theorem normal_nilpotent_of_initial_radical [IsLocalRing R] [IsNoetherianRing R]
    {ι : Type*} (y : ι → R) (J : Ideal R) (generate : Ideal.span (Set.range y) = J)
    (initial : ∀ i, normalLift J 1 (y i) (by rw [pow_one, ← generate]; exact Ideal.subset_span ⟨i,rfl⟩)
      ∈ (normalErrorIdeal J (maximalIdeal R)).radical) : IsNilpotent J := by
  let y' (i : ι) := normalLift J 1 (y i) (by rw [pow_one, ← generate]; exact Ideal.subset_span ⟨i,rfl⟩)
  let H := Ideal.span (Set.range y')
  have le : H ≤ (normalErrorIdeal J (maximalIdeal R)).radical :=
    Ideal.span_le.mpr fun _ ⟨i,eq⟩ => eq ▸ initial i
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le (IsNoetherian.noetherian H)
  have first := normalLift_on_span y J generate H (fun i => Ideal.subset_span ⟨i,rfl⟩)
  have incl : J^d ≤ maximalIdeal R • J^d := fun x hx =>
    (normalLift_mem_error hx).mp (hd (normalLift_mem_power first d x hx))
  exact ⟨d, Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
    incl (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])⟩

end Ericksen.AppendixJ
