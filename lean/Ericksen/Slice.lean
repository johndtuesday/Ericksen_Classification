import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Ericksen.G

/-- Four complementary curvature/prolongation rows of G.S1 restricted to x = 0.
Only the scalar elimination is performed here. -/
theorem zeroBracketRows {K : Type*} [Field K] [CharZero K]
    (ρ q₀ q₁ q₂ q₄ : K) (hρ : ρ ≠ 0) (hgap : ρ + 1 ≠ 0)
    (h₀ : q₁ * (6*q₀-ρ*q₄) = 0) (h₁ : q₂ * (3*q₀-ρ*q₄) = 0)
    (h₈ : -ρ*(ρ+1)*q₄^2 + 8*(ρ+1)*q₁^2 + 4*q₂^2 = 0)
    (h₁₄ : ρ*(ρ+1)*q₄^2 + 4*(ρ+1)*q₁^2 + 8*q₂^2 = 0) :
    q₄ = 0 ∧ q₁ = 0 ∧ q₂ = 0 := by
  have hA : (ρ+1)*(4*q₁^2-ρ*q₄^2) = 0 := by linear_combination (2*h₈-h₁₄)/3
  have ha := (mul_eq_zero.mp hA).resolve_left hgap
  have hb : 4*q₂^2+ρ*(ρ+1)*q₄^2 = 0 := by linear_combination (2*h₁₄-h₈)/3
  have h4 : q₄ = 0 := by
    by_contra hn
    have h1 : q₁ ≠ 0 := by intro h; simp [h,hρ,hn] at ha
    have h2 : q₂ ≠ 0 := by intro h; simp [h,hρ,hgap,hn] at hb
    have t := (mul_eq_zero.mp h₀).resolve_left h1
    have s := (mul_eq_zero.mp h₁).resolve_left h2
    have hm : ρ*q₄ = 0 := by linear_combination t-2*s
    exact (mul_ne_zero hρ hn) hm
  subst q₄
  simp at ha hb
  exact ⟨rfl,ha,hb⟩

end Ericksen.G
