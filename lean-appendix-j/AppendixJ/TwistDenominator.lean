import AppendixJ.TwistLift

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1100000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  (G : GenericSlice K Z) (L : TwistSystem K) (r s : ℕ)

def twistDenominators : Set P :=
  {f | ∃ n : ℕ, IsWeightedHomogeneous cylinderWeight f (n+r) ∧
    G.φ f ∈ L.lifts (gradeImage G (n+s))}

def LocalTwist : Prop :=
  ∀ y : ProjectiveReading Z, ∃ u : Fin 3 → K, (∀ i, u i ∈ G.ring y.q y.x) ∧
    L.holds (G.φ (X y.q)^r) ((G.φ (X y.q)^s) • u)

/-- Clear a tuple in a single common grade without losing the chosen
point. All denominators have the same weight as their numerators. -/
theorem clear_twist_row {x : Fin 17 → ℂ} {y : ProjectiveReading Z} {t : ℂˣ}
    (h : y.x = scale cylinderWeight t x) (u : Fin 3 → K)
    (reg : ∀ i, u i ∈ G.ring y.q y.x) (I : Finset (Fin 3)) :
    ∃ (n : ℕ) (d : P), IsWeightedHomogeneous cylinderWeight d n ∧
      eval x d ≠ 0 ∧ ∀ i ∈ I, G.φ d * u i ∈ gradeImage G n := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,1,by simpa using isWeightedHomogeneous_C cylinderWeight (1:ℂ),
      by simp,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨n,d,hd,nd,all⟩ := ih
    obtain ⟨e,⟨k,b,he,hb,eq⟩,ne⟩ := denominator_at_reading G h (reg i)
    refine ⟨n+k,d*e,hd.mul he,by rw [map_mul]; exact mul_ne_zero nd ne,?_⟩
    intro j hj
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [mul_assoc,mul_comm (G.φ e),eq]
      exact gradeImage_product G (gradeImage_mem G hd) (gradeImage_mem G hb)
    · rw [mul_right_comm]
      exact gradeImage_product G (all j hj) (gradeImage_mem G he)

theorem twist_denominator_at (loc : LocalTwist G L r s)
    {x : Fin 17 → ℂ} {y : ProjectiveReading Z} {t : ℂˣ}
    (h : y.x = scale cylinderWeight t x) :
    ∃ d ∈ twistDenominators G L r s, eval x d ≠ 0 := by
  obtain ⟨u,reg,eq⟩ := loc y
  obtain ⟨n,d,hd,ne,hrow⟩ := clear_twist_row G h u reg Finset.univ
  have pw : IsWeightedHomogeneous cylinderWeight ((X y.q : P)^r) r := by
    simpa [y.slice.weight] using (isWeightedHomogeneous_X ℂ cylinderWeight y.q).pow r
  refine ⟨d * X y.q^r,⟨n,hd.mul pw,?_⟩,?_⟩
  · rw [map_mul,map_pow]
    refine ⟨G.φ d • (G.φ (X y.q)^s • u),?_,L.scale _ eq⟩
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (_^s),← mul_assoc]
    exact gradeImage_product G (hrow i (Finset.mem_univ i)) (gradeImage_pivot G y s)
  · rw [map_mul,map_pow,eval_X]
    exact mul_ne_zero ne (pow_ne_zero _ (reading_before_scale h).1)

end Ericksen.AppendixJ
