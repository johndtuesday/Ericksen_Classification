import AppendixJ.CurveTensor

namespace Ericksen.AppendixJ
open Matrix
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem three_pair_vanishing (r : Fin 3 → Fin 3 → K)
    (diag : ∀ i, r i i = 0) (flip : ∀ i j, r i j = 0 → r j i = 0)
    (a : r 1 0 = 0) (b : r 2 0 = 0) (c : r 2 1 = 0) : ∀ i j, r i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact flip 1 0 a
  · exact flip 2 0 b
  · exact a
  · exact diag 1
  · exact flip 2 1 c
  · exact b
  · exact c
  · exact diag 2

variable [Algebra ℂ K] {F : CurveFrame K} {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K}

/-- In the six-slot test the three missing mixed entries follow
from Bianchi at the three outputs. The two skew symmetries fill
the tensor, without an extra curvature assumption. -/
theorem connection_of_six {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (sk : ∀ i, RulerSkew (fun n => algebraMap ℂ K (d n)) (Γ i))
    (tor : ∀ i j k, Γ i k j - Γ j k i = F.b i j k)
    (jac : FrameJacobi F) (six : CurveSix F Γ) : CurveConnection F Γ := by
  let R := curveR F Γ
  have e (i j k) : R i j k k = 0 := by
    have t := curve_last_pair sk F i j k k
    rw [← two_mul] at t
    exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by norm_num))).resolve_left
      (complex_scalar_ne (hd k))
  have f (i j k l) (z : R i j k l = 0) : R i j l k = 0 := by
    have t := curve_last_pair sk F i j k l
    change curveR F Γ i j k l = 0 at z
    rw [z,mul_zero,zero_add] at t
    exact (mul_eq_zero.mp t).resolve_left (complex_scalar_ne (hd k))
  have b (l) : R 0 1 2 l + R 1 2 0 l - R 0 2 1 l = 0 := curve_bianchi jac tor _ _ _ _
  change R 0 1 1 0 = 0 ∧ R 0 2 2 0 = 0 ∧ R 1 2 2 1 = 0 ∧ R 0 1 2 0 = 0 ∧
    R 0 1 2 1 = 0 ∧ R 0 2 1 2 = 0 at six
  obtain ⟨a,c,g,h,u,w⟩ := six
  have x : R 0 2 1 0 = 0 := by linear_combination h + e 1 2 0 - b 0
  have y : R 1 2 0 1 = 0 := by linear_combination b 1 - u + e 0 2 1
  have z : R 1 2 0 2 = 0 := by linear_combination b 2 - e 0 1 2 + w
  have r01 := three_pair_vanishing _ (e 0 1) (f 0 1) a h u
  have r02 := three_pair_vanishing _ (e 0 2) (f 0 2) x c (f 0 2 1 2 w)
  have r12 := three_pair_vanishing _ (e 1 2) (f 1 2) (f 1 2 0 1 y) (f 1 2 0 2 z) g
  refine ⟨tor,?_⟩
  intro i j l k
  apply sub_eq_zero.mp
  change R i j k l = 0
  have diag (a) : R a a k l = 0 := by
    have t : R a a k l = -R a a k l := curve_first_pair F Γ _ _ _ _
    linear_combination t/2
  have rev (a b) (r : R a b k l = 0) : R b a k l = 0 :=
    (curve_first_pair F Γ _ _ _ _).trans (by rw [show curveR F Γ a b k l = 0 from r,neg_zero])
  exact three_pair_vanishing (fun a b => R a b k l) diag rev
    (rev _ _ (r01 k l)) (rev _ _ (r02 k l)) (rev _ _ (r12 k l)) i j

end Ericksen.AppendixJ
