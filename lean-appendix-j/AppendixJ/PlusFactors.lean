import AppendixJ.PlusDomain
import AppendixJ.TiltPowers

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u a : ℂ}

theorem Domain.gm (c : Domain s u a) : (Angle.gm s u).eval (a^2) ≠ 0 := by
  have n := sub_ne_zero.mpr c.spec.su
  have e : (Angle.gm s u).eval (a^2) = (s-u)*(ratio s u*a^2-1) := by
    simp only [Angle.gm,Angle.eval_step,Polynomial.eval_C,ratio,gap]
    field_simp [n]; ring
  rw [e]
  exact mul_ne_zero n c.minus

theorem Domain.factors (c : Domain s u a) :
    firstFactor s u a ≠ 0 ∧ nextFactor s u a ≠ 0 := by
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  exact ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) c.nz) c.spec.u0)
    (pow_ne_zero _ sn)) (mul_ne_zero un c.gm),div_ne_zero (mul_ne_zero (by norm_num) c.gm)
      (mul_ne_zero un c.spec.s0)⟩

theorem Domain.first_cont (c : Domain s u a) :
    ContinuousAt (firstFactor s u) a := by
  have nz := mul_ne_zero (sub_ne_zero.mpr c.spec.u1) c.gm
  have g : ContinuousAt (fun t : ℂ => (Angle.gm s u).eval (t^2)) a :=
    (Angle.gm s u).continuous.continuousAt.comp (continuousAt_id.pow 2)
  exact ContinuousAt.div (by fun_prop) (continuousAt_const.mul g) nz

theorem next_cont (s u a : ℂ) : ContinuousAt (nextFactor s u) a := by
  have g : ContinuousAt (fun t : ℂ => (Angle.gm s u).eval (t^2)) a :=
    (Angle.gm s u).continuous.continuousAt.comp (continuousAt_id.pow 2)
  exact (continuousAt_const.mul g).div_const _

/-- At this signed root exactly one factor remains undecided.
It vanishes precisely at the geometric progression. -/
theorem head_identity (c : Domain s u a) (loss : r s u a = -1) :
    3*(Angle.D s u).eval (a^2) / ((s-1)*(s-u)) =
      4*(s-u^2)/(s*(u-1)) := by
  have h := sub_ne_zero.mpr c.spec.su
  have sn := sub_ne_zero.mpr c.spec.s1
  have b := sub_ne_zero.mpr c.spec.u1
  have n := c.spec.s0
  have e : a^2 = -(s-u)/(s*(u-1)) := by
    unfold r ratio gap at loss
    field_simp at loss ⊢
    linear_combination loss
  rw [e]
  apply (div_eq_div_iff (mul_ne_zero sn h) (mul_ne_zero n b)).mpr
  simp only [Angle.D,Angle.H,Angle.eval_step,Polynomial.eval_C]
  field_simp [n,b]
  ring

theorem head_iff (c : Domain s u a) (loss : r s u a = -1) :
    (Angle.D s u).eval (a^2) = 0 ↔ s = u^2 := by
  have h := head_identity c loss
  have n := mul_ne_zero c.spec.s0 (sub_ne_zero.mpr c.spec.u1)
  have d := mul_ne_zero (sub_ne_zero.mpr c.spec.s1) (sub_ne_zero.mpr c.spec.su)
  have t := congrArg (fun x : ℂ => x = 0) h
  simpa [div_eq_zero_iff,n,d,sub_eq_zero] using t

end
end Ericksen.AppendixJ.Plus
