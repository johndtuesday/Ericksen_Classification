import AppendixJ.MinusEntries
import AppendixJ.PencilChart

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Pivot
noncomputable section
set_option maxHeartbeats 3000000

variable {s u a : ℂ}

/-- Gap coordinates are available even where a signed pivot vanishes. -/
theorem coordinates (spec : Angle.Simple s u) : Pencil.Data s u (gap s u) (ratio s u) := by
  have en : s-u ≠ 0 := sub_ne_zero.mpr spec.su
  have b : u-1 ≠ 0 := sub_ne_zero.mpr spec.u1
  have sn : s-1 ≠ 0 := sub_ne_zero.mpr spec.s1
  have hm : gap s u ≠ 0 := div_ne_zero b en
  have hp : ratio s u ≠ 0 := mul_ne_zero spec.s0 hm
  have g : gap s u+1 = (s-1)/(s-u) := by unfold gap; field_simp
  have j : gap s u+1 ≠ 0 := g.symm ▸ div_ne_zero sn en
  have e : ratio s u+1 = u*(gap s u+1) := by unfold ratio gap; field_simp; ring
  have v : ratio s u-gap s u = (s-1)*gap s u := by unfold ratio; ring
  refine ⟨spec,rfl,rfl,?_,?_,?_,?_,?_,?_,hm,hp,j,?_,?_⟩
  · rw [g]; unfold gap Pivot.scale; field_simp
  · rw [v,g]; unfold gap; field_simp; ring
  · rw [v,g]; unfold gap; field_simp
  · rw [v,mul_div_cancel_right₀ _ hm]
  · exact (mul_div_cancel_right₀ _ hm).symm
  · rw [e,mul_div_cancel_right₀ _ j]
  · rw [e]; exact mul_ne_zero spec.u0 j
  · rw [v]; exact mul_ne_zero sn hm

def radius (s a : ℂ) := s*a^4

structure Domain (s u a : ℂ) : Prop where
  spec : Angle.Simple s u
  loss : ratio s u*a^2 = 1

variable (c : Domain s u a)
include c

theorem Domain.data : Pencil.Data s u (gap s u) (ratio s u) := coordinates c.spec

theorem Domain.nz : a ≠ 0 := by
  intro e
  have l := c.loss
  simp [e] at l

theorem Domain.inv : (ratio s u)⁻¹ = a^2 := inv_eq_of_mul_eq_one_right c.loss

theorem Domain.scale_ne : Pivot.scale s u ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr c.spec.s1) (sub_ne_zero.mpr c.spec.u1)

theorem Domain.units : Units a (radius s a) := by
  have ha := pow_ne_zero 2 c.nz
  have d := c.data
  refine ⟨c.nz,mul_ne_zero c.spec.s0 (pow_ne_zero _ c.nz),?_,?_⟩
  · convert mul_ne_zero d.jp ha using 1
    linear_combination -c.loss
  · have m : s*gap s u*a^2 = 1 := c.loss
    have e : gap s u * (a^2+radius s a) = (gap s u+1)*a^2 := by
      unfold radius
      linear_combination a^2*m
    exact right_ne_zero_of_mul (e.symm ▸ mul_ne_zero d.jm ha :
      gap s u * (a^2+radius s a) ≠ 0)

theorem progression : radius s a = 1 ↔ s = u^2 := by
  have g : s*(u-1)*a^2 = s-u := by
    have k := c.loss
    unfold ratio gap at k
    field_simp [sub_ne_zero.mpr c.spec.su] at k
    linear_combination k
  constructor
  · intro r
    unfold radius at r
    have e : (s-u)^2 = s*(u-1)^2 := by
      linear_combination -(s*(u-1)*a^2+(s-u))*g + s*(u-1)^2*r
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr c.spec.s1)
    linear_combination e
  · intro r
    have q : u*a^2 = 1 := by
      rw [r] at g
      apply mul_left_cancel₀ (mul_ne_zero c.spec.u0 (sub_ne_zero.mpr c.spec.u1))
      linear_combination g
    rw [radius,r,show u^2*a^4 = (u*a^2)^2 by ring,q,one_pow]

theorem away (off : s ≠ u^2) (real : s+1 ≠ 0) : Away a (radius s a) := by
  refine ⟨c.units,?_,sub_ne_zero.mpr (mt (progression c).mp off)⟩
  convert mul_ne_zero real (pow_ne_zero 4 c.nz) using 1
  unfold radius
  ring

end
end Ericksen.AppendixJ.Minus
