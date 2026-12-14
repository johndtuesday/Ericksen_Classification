import AppendixJ.TiltAssembly
import AppendixJ.SectionTests
import AppendixJ.AngleSelection

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section Jet
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000

/-- A single good specialization excludes a prime of excessive
dimension from containing the entire cylinder line. -/
theorem missing_point {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Coefficients s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  obtain ⟨b,bn,reg,alt,iso⟩ := Angle.good_point spec
  exact Section.separate inc spec large ⟨b,iso,fixed spec reg (data b bn reg alt)⟩

structure Checks (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    Coefficients s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Checks s u

theorem polynomial_tests (data : AllChecks) : Section.AllSpectra := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => fixed (Angle.of_real pos up s1 u1 su) reg (p.fixed a ha reg alt),
    p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecks) : Jet.finiteTests :=
  Section.finite_tests (polynomial_tests data)

end
end Ericksen.AppendixJ.Pivot
