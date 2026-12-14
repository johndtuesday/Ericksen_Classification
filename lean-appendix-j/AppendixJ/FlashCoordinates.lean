import AppendixJ.FlashInputs

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Minus.Sparse (mon)
theorem line_cuts (a : ℂ) (y : Axial.Y) :
    line a y 0 = 0 ∧ line a y 1 = 0 ∧ line a y 4 = 0 := by
  simp [line,arc,Polar.arc,Bag.read,linear,Bag.empty,val]
theorem lifted_cuts (a x t : ℂ) :
    lifted a x t 0 = 0 ∧ lifted a x t 1 = 0 ∧ lifted a x t 4 = 0 := by
  simp [lifted,arc,Polar.arc,Bag.read,plane,bend,Bag.empty,val]

theorem centered (a : ℂ) (y : Axial.Y) (v w : Fin 17 → Bag) (i : Fin 17) :
    (arc a y v w i).coeff 0 = 0 := by
  simp [arc,Polar.arc]

theorem line_free (a : ℂ) (y : Axial.Y) (i : Fin 7) :
    line a y (collisionSlots.free i) = Polynomial.C (y i)*Polynomial.X := by
  fin_cases i <;> norm_num [line,arc,Polar.arc,collisionSlots,Bag.read,linear,Bag.empty,val,
    Ratio.read,Form.read,free_monomial,Axial.monomial,mon,freeVars,Fin.ofNat']

theorem lifted_free {a : ℂ} (h : Regular a) (x t : ℂ) (i : Fin 7) :
    lifted a x t (collisionSlots.free i) = Polynomial.C (collisionPlane a x t i)*Polynomial.X := by
  have g := h.gap
  have n := h.nz
  have step : (plane (collisionSlots.free i)).read a (freeVars (pt x t)) =
      collisionPlane a x t i := by
    fin_cases i <;> norm_num [collisionSlots,Bag.read,plane,Bag.empty,val,base,
      Ratio.read,Form.read,mon,freeVars,Fin.ofNat',pt,collisionPlane]
    all_goals field_simp; ring_nf <;> simp
  have z : bend (collisionSlots.free i) = Bag.empty := by fin_cases i <;> rfl
  simp only [lifted,arc,Polar.arc,z,step]
  simp [Bag.read,Bag.empty,val]
end
end Ericksen.AppendixJ.Collision
