import AppendixJ.SweepLabels
import AppendixJ.ThirdMoving

namespace Ericksen.AppendixJ.Sweep
open Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Away from the progression there are two moving rank tests.
The endpoint can be met in either planar order. -/
structure Generic (s u : ℝ) : Prop where
  endpoint : ∃ d, Endpoint s u d
  plus : ∀ a : ℂ, a^2 ≠ 11 → a^2 = -Third.rankValue s u → Relative s u a plusSection
  minus : ∀ a : ℂ, a^2 ≠ 11 → a^2 = Third.rankValue s u → Relative s u a minusSection

/-- When the axial value is the geometric mean, the two signs are
treated by different tests. -/
structure Special (s u : ℝ) : Prop where
  endpoint : ∃ d, Endpoint s u d
  negative : ∀ a : ℂ, a^2 ≠ 11 → (u:ℂ)*a^2 = 1 → Relative s u a minusCollisionSection
  quartics : ∀ a : ℂ, (u:ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, (u:ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)

def Extreme (s u : ℝ) :=
  Generic s u ∧ Generic (1/s) (u/s) ∧ Generic u s ∧ Generic (1/u) (s/u)

/-- The geometric progression affects only the middle axis. -/
def Required (s u : ℝ) :=
  Extreme s u ∧
    (u*s ≠ 1 → Generic (u/s) (1/s) ∧ Generic (s/u) (1/u)) ∧
    (u*s = 1 → Special (u/s) (1/s) ∧ Special (s/u) (1/u))

variable {s u : ℝ}

theorem off_required (off : u*s ≠ 1) : Required s u ↔ sixOrders Generic s u := by
  simp only [Required,Extreme,sixOrders,ne_eq,off,not_false_eq_true,true_implies,false_implies,
    and_true,and_assoc]

theorem on_required (on : u*s = 1) :
    Required s u ↔ Extreme s u ∧ Special (u/s) (1/s) ∧ Special (s/u) (1/u) := by
  simp [Required,on]

end
end Ericksen.AppendixJ.Sweep
