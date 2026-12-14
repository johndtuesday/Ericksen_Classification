import AppendixJ.PolarEquivalence
import AppendixJ.PolarWitness

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

/-- The displayed vector provides a sufficient route to the earlier
cubic comparison. Other vectors can also pass the span test. -/
theorem from_pairings {s u : ℝ} {a : ℂ} (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) (data : Pairings s u a) :
    Pencil.Cubic s u a :=
  realize (Angle.regular_iff.mp reg).2.2.2.2.1 (from_explicit reg alt data)

/-- The finite test at regular angles excludes containment of the
whole cylinder line by an oversized component. -/
theorem separation {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Test s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  exact Pencil.separation spec inc large fun a ha reg alt =>
    realize (Angle.regular_iff.mp reg).2.2.2.2.1 (data a ha reg alt)

structure ChecksD (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    Test s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecksD : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → ChecksD s u

theorem previous (data : AllChecksD) : Pencil.AllChecksC := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => realize (Angle.regular_iff.mp reg).2.2.2.2.1
    (p.fixed a ha reg alt),p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecksD) : Jet.finiteTests := Pencil.finite (previous data)

end
end Ericksen.AppendixJ.Polar
