import AppendixJ.SweepAmbient
import AppendixJ.ThirdBound
import AppendixJ.SweepMinor

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Jet Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The polynomial tests that remain after the ordinary moving section.
For each fixed spectrum, only one side of the progression split is used. -/
structure Residual (s u : ℝ) : Prop where
  endpoint : ∃ d, Endpoint s u d
  plus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = -Third.rankValue s u → Relative s u a plusSection
  minus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = Third.rankValue s u → Relative s u a minusSection
  negative : ∀ a : ℂ, a^2 ≠ 11 → s = u^2 → a^2 = Third.rankValue s u →
    Relative s u a minusCollisionSection
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)

def Tests : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Residual s u

variable {s u : ℝ}

theorem restrict {values : Finset ℂ} (p : Third.Checks s u values) : Residual s u :=
  ⟨p.endpoint,p.moving.plus,p.moving.minus,p.moving.negative,p.quartics,p.poles⟩

theorem empty (p : Residual s u) : Third.Checks s u ∅ :=
  ⟨p.quartics,p.poles,p.endpoint,fun _ _ _ h => by simp at h,
    p.plus,p.minus,p.negative⟩

theorem chart (spec : Angle.Simple s u) {I : Ideal P} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    (p : Residual s u) : ChartRows I s u :=
  ⟨Third.independent spec inc,Third.at_endpoint inc (empty p),fun _ ha good hit =>
    Third.at_mixing spec inc (empty p) ha good hit
      ((contact spec inc large ha hit).imp_right Or.inl)⟩

theorem finite (data : Tests) : Jet.finiteTests := by
  intro s u pos up s1 u1 su I minI large _
  letI := minI.1.1
  exact chart (Angle.of_real pos up s1 u1 su) minI.1.2 large (data s u pos up s1 u1 su)

/-- Compatibility with the earlier, longer list. -/
theorem tests_of_old (older : Third.AllChecks) : Tests :=
  fun s u hs hu s1 u1 su => restrict (older s u hs hu s1 u1 su)

end
end Ericksen.AppendixJ.Sweep
