import AppendixJ.BalanceBridge
import AppendixJ.PolarBound

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open MvPolynomial Jet Section Pivot
/-- Recover the fixed-angle obstruction from the remaining profile
identities. No assumption of constant rank of the five columns occurs. -/
theorem separation {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Profiles s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  exact Polar.separation spec inc large fun a ha reg alt =>
    Polar.from_explicit reg alt (pairings (Angle.regular_iff.mp reg).2.2.2.2.1 (data a ha reg alt))

structure ChecksE (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    Profiles s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecksE : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → ChecksE s u

theorem previous (data : AllChecksE) : Polar.AllChecksD := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => Polar.from_explicit reg alt
    (pairings (Angle.regular_iff.mp reg).2.2.2.2.1 (p.fixed a ha reg alt)),
    p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecksE) : Jet.finiteTests := Polar.finite (previous data)

end
end Ericksen.AppendixJ.Balance
