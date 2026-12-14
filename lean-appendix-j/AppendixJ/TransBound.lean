import AppendixJ.TransRemainder
import AppendixJ.PolarBound

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

theorem cubic {s u : ℝ} {a : ℂ} (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) (data : Comparison s u a) :
    Pencil.Cubic s u a :=
  Polar.from_pairings reg alt ((comparison_iff (Angle.regular_iff.mp reg).2.2.2.2.1).mp data)

theorem separation {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Comparison s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I :=
  Pencil.separation spec inc large fun a ha reg alt => cubic reg alt (data a ha reg alt)

/-- All fixed-angle quadratic comparisons have been discharged. -/
structure ChecksF (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    PlaneTest s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecksF : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → ChecksF s u

theorem previous (data : AllChecksF) : Pencil.AllChecksC := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => cubic reg alt (from_plane (Angle.regular_iff.mp reg).2.2.2.2.1 (p.fixed a ha reg alt)),
    p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecksF) : Jet.finiteTests := Pencil.finite (previous data)

end
end Ericksen.AppendixJ.Transverse
