import AppendixJ.QuadAxis

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} {z w : V}

def crossA (a m h : ℂ) (z w : V) :=
  -8*a*m*z 4*w 4 + 8*a*z 3*w 3 + 4/h*(z 12*w 2+w 12*z 2) +
    4*(z 10*w 3+w 10*z 3) - 2*(z 13*w 5+w 13*z 5) -
    4*(z 6*(w 11+w 12) + w 6*(z 11+z 12))

theorem nextA (s u a : ℂ) (z : V) :
    next s u a 2 3 (qa a (gap s u) (Pivot.scale s u)) z =
      crossA a (gap s u) (Pivot.scale s u) z (shift s u a 2 z) := by
  simp only [next,polar,rate,qa,crossA,Pi.add_apply]
  change 0 * _ * _ + _ = _
  ring

theorem no_motion (e : Quiet w) (i : Fin 17)
    (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13) :
    shift s u a 2 (z+w) i = shift s u a 2 z i ∧ shift s u a 2 w i = 0 := by
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [shift,turn,rate,bracketLin,gradientLin,e.x5,e.x8,e.x12,e.x13,e.x14,e.x16]

theorem twice (c : Chart s u a) (h : Aligned s u a z) :
    squareRow s u a z = 2*qa a (gap s u) (Pivot.scale s u) (shift s u a 2 z) := by
  let w := shift s u a 2 z
  have hw : Quiet w := quiet c h
  have t := no_motion (s:=s) (u:=u) (a:=a) (z:=z) hw
  rw [squareRow,next,show rate a 2 = 0 by rfl,zero_mul,zero_mul,zero_add]
  change polar _ z w = 2*qa _ _ _ w
  rw [polar,nextA,nextA,nextA]
  simp only [crossA,qa,Pi.add_apply,(t 2 (by decide)).1,(t 2 (by decide)).2,
    (t 3 (by decide)).1,(t 3 (by decide)).2,
    (t 4 (by decide)).1,(t 4 (by decide)).2,
    (t 5 (by decide)).1,(t 5 (by decide)).2,
    (t 6 (by decide)).1,(t 6 (by decide)).2,
    (t 10 (by decide)).1,(t 10 (by decide)).2,
    (t 11 (by decide)).1,(t 11 (by decide)).2,
    (t 12 (by decide)).1,(t 12 (by decide)).2,
    (t 13 (by decide)).1,(t 13 (by decide)).2]
  unfold w
  ring

theorem axial_value (c : Chart s u a) (h : Aligned s u a z) :
    squareRow s u a z = -16*a*u*(s-1)/(s-u)*z 8*z 13 := by
  rw [twice c h]
  have hw := quiet c h
  simp only [qa,hw.x12,hw.x5,hw.x13]
  simp [shift,turn,bracketLin,gradientLin,rate,h.five,ratio,gap]
  have sn := sub_ne_zero.mpr c.spec.u1
  have su := sub_ne_zero.mpr c.spec.su
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  generalize e1 : s-u = g at su ⊢
  generalize e2 : u-1 = b at sn ⊢
  have eg : b*b⁻¹*(g*g⁻¹) = 1 := by rw [mul_inv_cancel₀ sn,mul_inv_cancel₀ su,one_mul]
  have es : b*b⁻¹*(s*s⁻¹) = 1 := by rw [mul_inv_cancel₀ sn,mul_inv_cancel₀ c.spec.s0,one_mul]
  linear_combination (-8*a*g*z 13^2*b⁻¹) * eg + (8*a*g⁻¹*z 13*u*z 8*(1-s)) * es

theorem axial_square (c : Chart s u a) (y : Fin 7 → ℂ) :
    squareRow s u a (direction s u a y) = firstFactor s u a * y 5^2 := by
  rw [axial_value c (aligned c y),firstFactor,(factors c).2]
  simp [direction,Pivot.linear,Pivot.scale]
  have sn := sub_ne_zero.mpr c.spec.u1
  have su := sub_ne_zero.mpr c.spec.su
  simp only [r,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem row156 {s u : ℝ} (c : Chart s u a) :
    agrees (tangent s u a) (corrected s u a 0 156) 2 (C (firstFactor s u a)*X 5^2) := by
  obtain ⟨g,h,e⟩ := obtain_profile (at156 c.spec a)
  have eq : g = C (firstFactor s u a)*X 5^2 := by
    apply MvPolynomial.funext
    intro y
    rw [e,axial_square c,map_mul,map_pow,eval_C,eval_X]
  exact eq ▸ h

end
end Ericksen.AppendixJ.Quadratic
