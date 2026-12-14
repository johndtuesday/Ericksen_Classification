import AppendixJ.PencilSupport

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}


/-- Only the cubic calculation remains as coefficient input on this
chart. The two weights of row 55 are fixed by its actual differential. -/
def Cubic (s u : ℝ) (a : ℂ) : Prop :=
  ∃ w, ∀ c : Chart s u a, ∃ (b : Fin 6 → ℂ) (l n : ℂ) (g : Poly 7),
    agrees (graph c) (combine (corrected s u a (correctedWeights s u a w)) b l n) 3 g ∧
    ∀ x t, eval (collisionPlane a x t) g = t^2*(x+Angle.slope s u (a^2)*t)

theorem restore_quadratics {s u : ℝ} {a : ℂ} (c : Chart s u a) (h : Cubic s u a) :
    Outstanding s u a := by
  obtain ⟨w,h⟩ := h
  obtain ⟨q,e⟩ := last c w
  exact ⟨_,q,e,h⟩

theorem complete {s u : ℝ} {a : ℂ} (c : Chart s u a) (h : Cubic s u a) : Higher s u a :=
  Quadratic.complete c (restore_quadratics c h)

/-- A single good specialization excludes a prime of excessive
dimension from containing the entire cylinder line. -/
theorem separation {s u : ℝ} (spec : Angle.Simple s u)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
      Cubic s u a) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  exact Pivot.missing_point spec inc large fun a ha reg alt =>
    (higher_iff (chart_of_regular spec reg)).mp (complete (chart_of_regular spec reg) (data a ha reg alt))

structure ChecksC (s u : ℝ) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    Cubic s u a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

def AllChecksC : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → ChecksC s u

theorem previous (data : AllChecksC) : AllChecksQ := by
  intro s u pos up s1 u1 su
  have p := data s u pos up s1 u1 su
  exact ⟨fun a ha reg alt => restore_quadratics (chart_of_regular (Angle.of_real pos up s1 u1 su) reg)
    (p.fixed a ha reg alt),p.quartics,p.poles,p.endpoint,p.moving⟩

theorem finite (data : AllChecksC) : Jet.finiteTests := Quadratic.finite (previous data)

end
end Ericksen.AppendixJ.Pencil
