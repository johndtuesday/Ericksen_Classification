import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- The nine entries of M(v)q in J.1.5, in the order 01, 02, 12.
Both M and T act on the selected derivatives, not on the bracket slots. -/
noncomputable def generatorRows (a b c h : ℂ) (q : Fin 6 → ℂ) : Fin 9 → ℂ :=
  ![a*q 0+c*q 1+a*h/2*q 4, b*q 0+c*q 2, 2*a*h*q 1+2*b*h/(h-1)*q 2,
    b*q 1+a*q 2+a*q 3, 2*a*(1-h)*q 1+c*(h-1)*q 4, c*q 3+b*h/2*q 4,
    2*b/(h-1)*q 2+c*q 4, -b*q 1-a*q 2+b*q 5, a*h/2*q 4+c*q 5]

noncomputable def higherRows (a b c h : ℂ) (t : Fin 2 → ℂ) : Fin 6 → ℂ :=
  ![c*t 0,a*t 0+a*h/2*t 1,b*t 0,b*h/2*t 1,c*t 1,a*h/2*t 1]

theorem generator_rows_sub (a b c h : ℂ) (q r : Fin 6 → ℂ) :
    generatorRows a b c h (q-r) = generatorRows a b c h q - generatorRows a b c h r := by
  funext i
  fin_cases i <;> simp [generatorRows] <;> ring

/-- The higher pair is uniquely determined even on a principal axis. -/
theorem higher_rows_injective {a b c h : ℂ} (hn : h ≠ 0)
    (dir : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Function.Injective (higherRows a b c h) := by
  intro t u same
  have row := congrFun same
  rcases dir with an | bn | cn
  · have y := mul_left_cancel₀ (div_ne_zero (mul_ne_zero an hn) two_ne_zero)
      (show a*h/2*t 1 = a*h/2*u 1 from row 5)
    have x : a*t 0+a*h/2*t 1 = a*u 0+a*h/2*u 1 := row 1
    rw [y] at x
    have z := mul_left_cancel₀ an (add_right_cancel x)
    funext j; fin_cases j <;> assumption
  · have x := mul_left_cancel₀ bn (show b*t 0 = b*u 0 from row 2)
    have y := mul_left_cancel₀ (div_ne_zero (mul_ne_zero bn hn) two_ne_zero)
      (show b*h/2*t 1 = b*h/2*u 1 from row 3)
    funext j; fin_cases j <;> assumption
  · have x := mul_left_cancel₀ cn (show c*t 0 = c*u 0 from row 0)
    have y := mul_left_cancel₀ cn (show c*t 1 = c*u 1 from row 4)
    funext j; fin_cases j <;> assumption

/-- In the full-support chart the six bend rows alone suffice. -/
theorem bend_rows_kernel {a b c h : ℂ} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0)
    (hn : h ≠ 0) (q : Fin 6 → ℂ)
    (a0 : a*q 0+c*q 1+a*h/2*q 4 = 0) (a1 : b*q 0+c*q 2 = 0)
    (a3 : b*q 1+a*q 2+a*q 3 = 0) (a5 : c*q 3+b*h/2*q 4 = 0)
    (a7 : -b*q 1-a*q 2+b*q 5 = 0) (a8 : a*h/2*q 4+c*q 5 = 0) : q = 0 := by
  have z4 : q 4 = 0 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero an bn) hn)
    (by linear_combination a*a5+b*a8-c*(a3+a7))
  have z5 : q 5 = 0 := mul_left_cancel₀ cn (by linear_combination a8-a*h/2*z4)
  have z3 : q 3 = 0 := mul_left_cancel₀ cn (by linear_combination a5-b*h/2*z4)
  have z0 : q 0 = 0 := mul_left_cancel₀ (mul_ne_zero an bn)
    (by linear_combination (b*a0+a*a1-c*a3+a*c*z3-a*b*h/2*z4)/2)
  have z1 : q 1 = 0 := mul_left_cancel₀ cn (by linear_combination a0-a*z0-a*h/2*z4)
  have z2 : q 2 = 0 := mul_left_cancel₀ cn (by linear_combination a1-b*z0)
  funext i; fin_cases i <;> assumption

/-- At least two components of the spatial generator are nonzero. -/
def OffAxis (a b c : ℂ) : Prop :=
  (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ c ≠ 0)

theorem off_axis_kernel {a b c h : ℂ} (hn : h ≠ 0) (h1 : h ≠ 1)
    (off : OffAxis a b c) (q : Fin 6 → ℂ) (zero : generatorRows a b c h q = 0) : q = 0 := by
  have row := congrFun zero
  have z0 := row 0
  have z1 := row 1
  have z2 := row 2
  have z3 := row 3
  have z4 := row 4
  have z5 := row 5
  have z7 := row 7
  have z8 := row 8
  have u := sub_ne_zero.mpr h1
  have v := sub_ne_zero.mpr h1.symm
  by_cases az : a = 0
  · have bc : b ≠ 0 ∧ c ≠ 0 := by simpa [OffAxis,az] using off
    obtain ⟨bn,cn⟩ := bc
    simp [generatorRows,az,bn,cn,hn,u,v] at z0 z1 z2 z4 z5 z7 z8
    simp [z2,bn] at z1
    simp [z4,cn] at z5
    funext i; fin_cases i <;> assumption
  by_cases bz : b = 0
  · have cn : c ≠ 0 := by simpa [OffAxis,az,bz] using off
    simp [generatorRows,az,bz,cn,hn,u,v] at z0 z1 z2 z4 z5 z8
    simp [z2,cn,u] at z4
    simp [z2,z4,az,cn] at z0 z8
    funext i; fin_cases i <;> assumption
  by_cases cz : c = 0
  · simp [generatorRows,az,bz,cz,hn,u,v] at z1 z2 z3 z4 z5 z7
    simp [z4,bz,hn,u] at z2
    simp [z4,z2,az,bz] at z3 z7
    funext i; fin_cases i <;> assumption
  exact bend_rows_kernel az bz cz hn q z0 z1 z3 z5 z7 z8

theorem off_axis_unique {a b c h : ℂ} (hn : h ≠ 0) (h1 : h ≠ 1) (off : OffAxis a b c) :
    Function.Injective (generatorRows a b c h) := by
  intro q r eq
  exact sub_eq_zero.mp (off_axis_kernel hn h1 off _ (by rw [generator_rows_sub,eq,sub_self]))

end Ericksen.AppendixJ
