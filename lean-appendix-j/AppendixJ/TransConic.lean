import AppendixJ.PolarDivision

namespace Ericksen.AppendixJ.Transverse
open Polar
noncomputable section
set_option maxHeartbeats 2000000

/-- Two cubics give the same obstruction when their difference vanishes
modulo the binary quadratic, including its multiplicity. -/
def SameRemainder (B C : ℂ) (f g : Binary) : Prop :=
  f.amplitude B C = g.amplitude B C ∧ f.last B C = g.last B C

variable {B C r s : ℂ}

theorem multiple_iff (f g : Binary) :
    SameRemainder B C f g ↔
    ∃ l n : ℂ, ∀ x t, f.value x t - g.value x t =
      (l*x+n*t)*(x^2+B*x*t+C*t^2) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨f.xxx-g.xxx,f.second B-g.second B,fun x t => ?_⟩
    have e := division f B C x t
    rw [h,k] at e
    linear_combination e - division g B C x t
  · rintro ⟨l,n,h⟩
    have atX := h 1 0
    have atT := h 0 1
    have add := h 1 1
    have sub := h 1 (-1)
    simp only [Binary.value] at atX atT add sub
    have x : f.xxx-g.xxx = l := by simpa using atX
    have t : f.ttt-g.ttt = n*C := by simpa using atT
    have y : f.xxt-g.xxt = l*B+n := by linear_combination add/2 - sub/2 - t
    have z : f.xtt-g.xtt = l*C+n*B := by linear_combination add/2 + sub/2 - x
    unfold SameRemainder Binary.amplitude Binary.last Binary.second
    constructor
    · linear_combination z - B*y + (B^2-C)*x
    · linear_combination t - C*y + B*C*x

/-- The divided difference extends across a repeated root. -/
def divided (f : Binary) (r s : ℂ) :=
  f.xxx*(r^2+r*s+s^2)+f.xxt*(r+s)+f.xtt

theorem divided_identity (f : Binary) (r s : ℂ) :
    f.value r 1 - f.value s 1 = (r-s)*divided f r s := by
  unfold divided Binary.value
  ring

theorem along_roots (f : Binary) (r s : ℂ) :
    f.value r 1 = r * f.amplitude (-(r+s)) (r*s) + f.last (-(r+s)) (r*s) ∧
    divided f r s = f.amplitude (-(r+s)) (r*s) := by
  unfold Binary.value Binary.amplitude Binary.last Binary.second divided
  constructor <;> ring

theorem compare_at_roots (f g : Binary) (r s : ℂ) :
    SameRemainder (-(r+s)) (r*s) f g ↔
      f.value r 1 = g.value r 1 ∧ divided f r s = divided g r s := by
  rw [(along_roots f r s).1,(along_roots g r s).1,(along_roots f r s).2,(along_roots g r s).2]
  constructor
  · rintro ⟨h,k⟩
    rw [h,k]
    exact ⟨rfl,rfl⟩
  · rintro ⟨e,h⟩
    rw [h] at e
    exact ⟨h,add_left_cancel e⟩

theorem distinct (f g : Binary) (ne : r ≠ s) :
    SameRemainder (-(r+s)) (r*s) f g ↔
      f.value r 1 = g.value r 1 ∧ f.value s 1 = g.value s 1 := by
  rw [compare_at_roots]
  constructor
  · rintro ⟨h,k⟩
    have e := divided_identity f r s
    rw [h,k,← divided_identity] at e
    exact ⟨h,sub_right_inj.mp e⟩
  · rintro ⟨h,k⟩
    refine ⟨h,mul_left_cancel₀ (sub_ne_zero.mpr ne) ?_⟩
    rw [← divided_identity,← divided_identity,h,k]

theorem repeated (f g : Binary) (r : ℂ) :
    SameRemainder (-(r+r)) (r*r) f g ↔
      f.value r 1 = g.value r 1 ∧
      3*f.xxx*r^2+2*f.xxt*r+f.xtt = 3*g.xxx*r^2+2*g.xxt*r+g.xtt := by
  have d (h : Binary) : divided h r r = 3*h.xxx*r^2+2*h.xxt*r+h.xtt := by
    unfold divided
    ring
  rw [compare_at_roots,d,d]

end
end Ericksen.AppendixJ.Transverse
