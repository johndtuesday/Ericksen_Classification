import Mathlib.Algebra.MvPolynomial.Funext
import AppendixJ.PencilChart
import AppendixJ.PencilForms

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

/-- Passing to a coordinate subspace gives membership in the ideal
of its defining linear equations, with no radical operation. -/
theorem restrict {q : Poly 7} (I : Ideal (Poly 7)) (v : Fin 7 → Poly 7)
    (near : ∀ i, v i - X i ∈ I) (h : ∀ y : F, eval (eval y ∘ v) q = 0) : q ∈ I := by
  have eq : bind₁ v q = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [show eval y (bind₁ v q) = eval (eval y ∘ v) q from
      eval₂Hom_bind₁ (RingHom.id ℂ) y v q,map_zero,h]
  have r := polynomial_readings_congr _ v X near q
  rw [aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply,eq,zero_sub,Ideal.neg_mem_iff] at r
  exact r

theorem restrict_two {q : Poly 7}
    (h : ∀ y : F, y 5 = 0 → y 1 = 0 → eval y q = 0) : q ∈ stageTwo := by
  let v : Fin 7 → Poly 7 := ![X 0,0,X 2,X 3,X 4,0,X 6]
  apply restrict _ v
  · intro i
    fin_cases i <;> simp [v] <;> apply Ideal.subset_span <;> simp
  · intro y
    exact h _ (by simp [v]) (by simp [v])

theorem restrict_three {q : Poly 7}
    (h : ∀ y : F, y 5 = 0 → y 1 = 0 → y 4 = -(1/(2*a)*y 6) → y 2 = 1/(2*a)*y 6 →
      eval y q = 0) : q ∈ stageThree a := by
  let v : Fin 7 → Poly 7 := ![X 0,0,C (1/(2*a))*X 6,X 3,-(C (1/(2*a))*X 6),0,X 6]
  apply restrict _ v
  · intro i
    have l : L a ∈ stageThree a := Ideal.subset_span (by simp)
    have t : T a ∈ stageThree a := Ideal.subset_span (by simp)
    fin_cases i <;> simp [v]
    · exact Ideal.subset_span (by simp)
    · simpa [T] using (stageThree a).neg_mem t
    · simpa [L,sub_eq_add_neg,add_comm] using (stageThree a).neg_mem l
    · exact Ideal.subset_span (by simp)
  · intro y
    exact h _ (by simp [v]) (by simp [v]) (by simp [v]) (by simp [v])

theorem restrict_square {q : Poly 7} (b c d : ℂ)
    (h : ∀ y : F, y 5 = 0 → y 1 = 0 →
      eval y q = b*(y 2+y 4)^2+c*((y 2+y 4)*y 4)+d*((y 2+y 4)*y 6)) :
    q ∈ stageTwo := by
  let v := C b*W^2+C c*(W*X 4)+C d*(W*X 6)
  have hv : v ∈ stageTwo :=
    stageTwo.add_mem (stageTwo.add_mem
      (stageTwo.mul_mem_left _ (Ideal.subset_span (by simp)))
      (stageTwo.mul_mem_left _ (Ideal.subset_span (by simp))))
      (stageTwo.mul_mem_left _ (Ideal.subset_span (by simp)))
  have k : q-v ∈ stageTwo := by
    apply restrict_two
    intro y f g
    simp [v,W,h y f g]
  simpa using stageTwo.add_mem k hv

end
end Ericksen.AppendixJ.Pencil
