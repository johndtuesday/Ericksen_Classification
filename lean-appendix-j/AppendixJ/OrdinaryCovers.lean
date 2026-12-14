import AppendixJ.CertifiedNormals

namespace Ericksen.AppendixJ
open MvPolynomial

/-- When the primary witness has a pole at H b = M, the first alternative
denominator multiplied by H is s M² + 5 H², and the second is 50 M. This
covers complex mixing parameters as well as real ones. -/
theorem ordinary_denominator_cover {s H M : ℝ} (pos : 0 < s) (nonzero : M ≠ 0) (b : ℂ) :
    (H : ℂ)*b - M ≠ 0 ∨
    ((s : ℂ)*M*b + 5*H ≠ 0 ∧ 9*(H : ℂ)*b + 41*M ≠ 0) := by
  by_cases first : (H : ℂ)*b - M = 0
  · right
    have hb := sub_eq_zero.mp first
    have good : 0 < s*M^2+5*H^2 := by positivity
    have hc : (s : ℂ)*M^2+5*(H : ℂ)^2 ≠ 0 := by exact_mod_cast good.ne'
    constructor
    · intro bad
      apply hc
      linear_combination H*bad - (s : ℂ)*M*hb
    · intro bad
      have z : (M : ℂ) = 0 := by linear_combination (bad - 9*hb)/50
      exact nonzero (by exact_mod_cast z)
  · exact Or.inl first

/-- On the ordered simple chamber the two existing square witnesses supply
one common PowerWitness input at every parameter of the ordinary chart.
The hypotheses refer only to the extra denominators of each witness. -/
theorem ordinary_powers_on_cover {s u : ℝ} (pos : 0 < s) (u1 : 1 < u) (a : ℂ)
    (rows : Set (MvPolynomial (Fin 6) ℂ))
    (primary : ((s-u : ℝ) : ℂ)*a^2 - (u-1 : ℝ) ≠ 0 →
      PowerWitness rows (ordinaryReadings a) (fun _ => 2))
    (alternate : (s : ℂ)*(u-1 : ℝ)*a^2 + 5*(s-u : ℝ) ≠ 0 →
      9*((s-u : ℝ) : ℂ)*a^2 + 41*(u-1 : ℝ) ≠ 0 →
      PowerWitness rows (ordinaryReadings a) (fun _ => 2)) :
    PowerWitness rows (ordinaryReadings a) (fun _ => 2) := by
  obtain h | ⟨h,g⟩ := ordinary_denominator_cover (H := s-u) (M := u-1) pos (by linarith) (a^2)
  · exact primary h
  · exact alternate h g

end Ericksen.AppendixJ
