import AppendixJ.QuadMatch
import AppendixJ.QuadTerminal
import AppendixJ.QuadOrigin

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

/-- The two equations in the second linear block and three vanishing
coordinates suffice to test the first square. -/
structure Aligned (s u a : ℂ) (z : V) : Prop where
  five : z 5 = a * ratio s u * z 8
  tilt : Pivot.scale s u * z 13 = -2*(ratio s u*a^2-1)*z 8
  x12 : z 12 = 0
  x14 : z 14 = 0
  x16 : z 16 = 0

structure Quiet (w : V) : Prop where
  x5 : w 5 = 0
  x8 : w 8 = 0
  x12 : w 12 = 0
  x13 : w 13 = 0
  x14 : w 14 = 0
  x16 : w 16 = 0

variable {s u a : ℂ} {z w : V}

theorem aligned (c : Chart s u a) (y : Fin 7 → ℂ) : Aligned s u a (direction s u a y) := by
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  simp [direction,Pivot.linear]
  field_simp [c.minus]
  ring

theorem quiet (c : Chart s u a) (h : Aligned s u a z) : Quiet (shift s u a 2 z) := by
  have spec := c.spec
  have rel := h.tilt
  have zv : z 13 = (-2*(ratio s u*a^2-1)*z 8)/Pivot.scale s u :=
    (eq_div_iff c.h).mpr ((mul_comm _ _).trans rel)
  have ds := sub_ne_zero.mpr spec.s1
  have sm : (s-u) ≠ 0 := sub_ne_zero.mpr spec.su
  have sn : (u-1) ≠ 0 := sub_ne_zero.mpr spec.u1
  constructor
  · simp [shift,turn,rate,bracketLin,h.x12]
  · simp [shift,turn,rate,bracketLin,h.x14]
  · simp [shift,turn,rate,gradientLin,h.five]
    rw [zv]
    unfold Pivot.scale ratio gap
    field_simp [sm,sn,spec.s0,ds]
    ring

  · simp [shift,turn,rate,gradientLin,h.x16]
  · simp [shift,turn,rate,gradientLin]
    rw [zv]
    unfold Pivot.scale ratio gap
    field_simp [sm,sn,spec.s0,ds]
    ring

  · simp [shift,turn,rate,last21 spec,h.five]
    rw [show Pivot.scale s u*(ratio s u*a^2+1)*z 13 =
      (ratio s u*a^2+1)*(Pivot.scale s u*z 13) by ring,rel]
    right
    ring

end
end Ericksen.AppendixJ.Quadratic
