import AppendixJ.BalanceLeading
import AppendixJ.PencilChart
import AppendixJ.QuadSquare

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000
open MvPolynomial Jet Section Pivot Normal Quadratic
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u m p a : ℂ}

/-- Only six coordinates of the transverse velocity enter the
polarizations. Its two terminal coordinates need not be calculated. -/
structure Velocity (m p a : ℂ) (z v : V) : Prop where
  three : v 3 = a*(p+1)*z 8
  four : v 4 = z 13/m
  six : v 6 = z 13
  seven : v 7 = -(a*(p+1)*z 8)
  ten : v 10 = -a^2*(p+1)*z 8-z 13
  eleven : v 11 = -a*z 13/m+a*(p+1)*z 8

theorem axial (d : Pencil.Data s u m p) {z : V} (h : Aligned s u a z) :
    Velocity m p a z (shift s u a 2 z) := by
  have k : u*(s-1)/(s-u) = p+1 := by
    rw [d.den,d.dm,d.eu]
    field_simp [d.hm,d.jm,d.hd]
    ring
  have l : u*(s-1)/(s*(u-1)) = (p+1)/p := by
    rw [d.dm,d.bm,d.eu,d.es]
    field_simp [d.hm,d.hp,d.jm,d.hd]
    ring
  have g : (s-u)/(u-1) = 1/m := by
    rw [← d.em,gap,one_div,inv_div]
  constructor
  · change a*u*z 8*(s-1)/(s-u) - 0*_ = _
    rw [← k]
    ring
  · change z 13*(s-u)/(u-1) - 0*_ = _
    linear_combination z 13*g
  · change z 13 - 0*_ = _
    ring
  · change -u*z 5*(s-1)/(s*(u-1)) - 0*_ = _
    rw [h.five,d.ep,zero_mul,sub_zero]
    calc
      _ = -(u*(s-1)/(s*(u-1)))*(a*p*z 8) := by ring
      _ = _ := by rw [l]; field_simp [d.hp]; ring
  · change -a^2*u*z 8*(s-1)/(s-u) - z 13 - 0*_ = _
    rw [← k]
    ring
  · change -a*z 13*(s-u)/(u-1) + u*z 5*(s-1)/(s*(u-1)) - 0*_ = _
    rw [h.five,d.ep,zero_mul,sub_zero]
    calc
      _ = -a*z 13*((s-u)/(u-1))+(u*(s-1)/(s*(u-1)))*(a*p*z 8) := by ring
      _ = _ := by rw [g,l]; field_simp [d.hp,d.hm]; ring

theorem axial_A (c : Chart s u a) (y : F) :
    next s u a 2 3 (qa a (gap s u) (Pivot.scale s u)) (direction s u a y) =
      predicted (gap s u) (ratio s u) a y 0 := by
  have d := Pencil.coordinates c
  have v := axial d (aligned c y)
  have h := quiet c (aligned c y)
  have r : a^2*ratio s u-1 ≠ 0 := by rw [mul_comm]; exact c.minus
  have t : direction s u a y 8 = eighth (gap s u) (ratio s u) a y := by
    simp [direction,Pivot.linear,eighth,d.eh]
  rw [nextA,← firstA c.m c.nz r y (direction s u a y) rfl t rfl rfl rfl rfl]
  simp only [crossA,readA,v.three,v.four,v.six,v.ten,v.eleven,h.x5,h.x12,h.x13,
    (aligned c y).x12,show direction s u a y 4 = 0 from rfl]
  ring


theorem axial_B (c : Chart s u a) (y : F) :
    next s u a 2 3 (fun z => Pivot.scale s u * qb (gap s u) (Pivot.scale s u) z) (direction s u a y) =
      predicted (gap s u) (ratio s u) a y 1 := by
  have d := Pencil.coordinates c
  have v := axial d (aligned c y)
  have h := quiet c (aligned c y)
  have r : a^2*ratio s u-1 ≠ 0 := by rw [mul_comm]; exact c.minus
  have t : direction s u a y 8 = eighth (gap s u) (ratio s u) a y := by
    simp [direction,Pivot.linear,eighth,d.eh]
  rw [← firstB c.m r y (direction s u a y) t rfl rfl rfl rfl rfl]
  simp only [next,polar,qb,Pi.add_apply,show rate a 2 = 0 from rfl,
    v.four,v.six,v.seven,v.eleven,h.x8,h.x13,h.x14,(aligned c y).x14,
    show direction s u a y 4 = 0 from rfl,readB]
  rw [d.eh]
  ring

end
end Ericksen.AppendixJ.Balance
