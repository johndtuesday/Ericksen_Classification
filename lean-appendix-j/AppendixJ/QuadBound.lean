import AppendixJ.QuadSupport
import AppendixJ.QuadSplice

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
/-- In the ordinary test only rows 51, 55, and 178 and the cubic comparison
are retained. The coefficients used by the cubic are unchanged. -/
def Outstanding (s u : ℝ) (a : ℂ) : Prop :=
  ∃ w q, LastThree s u a w q ∧ ∀ c : Chart s u a, ∃ (b : Fin 6 → ℂ) (l n : ℂ) (g : Poly 7),
    agrees (graph c) (combine (corrected s u a w) b l n) 3 g ∧
    ∀ x t, eval (collisionPlane a x t) g = t^2*(x+Angle.slope s u (a^2)*t)

theorem complete {s u : ℝ} {a : ℂ} (c : Chart s u a)
    (h : Outstanding s u a) : Higher s u a := by
  obtain ⟨w,q,test,cubic⟩ := h
  obtain ⟨p,hp⟩ := splice c (entries c) test
  refine ⟨trim w,p,hp,fun d => ?_⟩
  obtain ⟨b,l,n,g,k,e⟩ := cubic d
  refine ⟨b,l,n,g,?_,e⟩
  rw [unchanged]
  exact k

/-- A single good specialization excludes a prime of excessive
dimension from containing the entire cylinder line. -/
theorem separation {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Outstanding s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  exact Pivot.missing_point spec inc large fun a ha reg alt =>
    (higher_iff (chart_of_regular spec reg)).mp (complete (chart_of_regular spec reg) (data a ha reg alt))

structure ChecksQ (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    Outstanding s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecksQ : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → ChecksQ s u

theorem previous (data : AllChecksQ) : Normal.AllTests := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => complete (chart_of_regular (Angle.of_real pos up s1 u1 su) reg)
    (p.fixed a ha reg alt),p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecksQ) : Jet.finiteTests := Normal.finite_normal (previous data)

end
end Ericksen.AppendixJ.Quadratic
