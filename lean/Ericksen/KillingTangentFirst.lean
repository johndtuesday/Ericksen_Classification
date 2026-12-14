import Ericksen.KillingTangentRelations
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section
set_option maxHeartbeats 1800000

/-- Pointwise elimination for the first principal label. The first variation gives
the cubic relation; its normal variation is incompatible with six nonzero bends. -/
theorem tangent_first_elimination {B : Vec 6} {Z : V}
    (nz : ∀ k,B k≠0) (rows : tangentKillingRows 0 B Z) :
    let D := fun k=>netNormalizedTable B Z k 0
    tangentFirst 0 B=0 ∧ (tangentFirstRate 0 B D=0 → tangentSecond 0 B=0) ∧
      (tangentSecond 0 B=0 → tangentSecondRate 0 B D=0 → False) := by
  intro D
  let p := B 0
  have hp : p ≠ 0 := nz 0
  let r := B 1
  have hr : r ≠ 0 := nz 1
  let q := B 2
  have hq : q ≠ 0 := nz 2
  let u := B 3
  have hu : u ≠ 0 := nz 3
  let s := B 4
  have hs : s ≠ 0 := nz 4
  let v := B 5
  have hv : v ≠ 0 := nz 5
  let a := Z 0
  let b := Z 1
  let c := Z 2
  have kernel (k : Fin 6) : q*netNormalizedTable B Z k 1 + s*netNormalizedTable B Z k 2=0 := by
    have h:=rows k
    rw [Fin.sum_univ_three] at h
    change 0*netNormalizedTable B Z k 0 + q*netNormalizedTable B Z k 1 + s*netNormalizedTable B Z k 2=0 at h
    simpa only [zero_mul,zero_add,add_zero] using h
  have row0 : q*(b+3*p*r-(p+q)*(r+s)) + s*(-p^2-u*v) = 0 := kernel 0
  have row1 : q*(r^2-u*v) + s*(b) = 0 := kernel 1
  have row2 : q*(-s*(p+q)) + s*(q^2-r*s) = 0 := kernel 2
  have row3 : q*(r*(u+v)) + s*(c) = 0 := kernel 3
  have row5 : q*(a) + s*(-p*(u+v)) = 0 := kernel 5
  have first : p*q + r*s = 0 := by
    have product : (-s)*(p*q + r*s)=0 := by linear_combination row2
    exact (mul_eq_zero.mp product).resolve_left (by simpa using hs)
  have eqp : p = (-r*s)/(q) := by
    apply (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).2
    linear_combination first
  have eqb : b = (p^2*s - 2*p*q*r + p*q*s + q^2*r + q^2*s + s*u*v)/(q) := by
    apply (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).2
    linear_combination row0
  have eqc : c = (-q*r*(u + v))/(s) := by
    apply (eq_div_iff (by positivity : (s : ℝ) ≠ 0)).2
    linear_combination row3
  have eqa : a = (p*s*(u + v))/(q) := by
    apply (eq_div_iff (by positivity : (q : ℝ) ≠ 0)).2
    linear_combination row5
  let dp := v*(p+q)
  let dr := -u*(r+s)
  let dq := c+(p-2*q)*(u+v)+3*q*v
  let du := -u^2+r*s
  let ds := a-3*r*v+3*v*(r+s)-(u+v)*(r+s)
  let dv := v^2+p*q
  refine ⟨first, ?_, ?_⟩
  · intro h
    change dp*q+p*dq+(dr*s+r*ds) = 0 at h
    change q*q*v-s*s*u = 0
    have identity : dp*q+p*dq+(dr*s+r*ds) = (1)*(q*q*v-s*s*u) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqp]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    linarith only [identity,h]
  · intro second derivative
    change q*q*v-s*s*u = 0 at second
    change (dq*q+q*dq)*v+q*q*dv-((ds*s+s*ds)*u+s*s*du) = 0 at derivative
    have eqv : v = (s^2*u)/(q^2) := by
      apply (eq_div_iff (by positivity : (q^2 : ℝ) ≠ 0)).2
      linear_combination second
    have identity : q^2*((dq*q+q*dq)*v+q*q*dv-((ds*s+s*ds)*u+s*s*du)) = (-s*(q^2 + s^2))*(q^2*r + s*u^2) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqp, eqv]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    have nonzero : (-s*(q^2 + s^2)) ≠ 0 := by exact mul_ne_zero (neg_ne_zero.mpr hs) (by positivity)
    have third : q^2*r + s*u^2 = 0 := (mul_eq_zero.mp (identity.symm.trans (by rw [derivative,mul_zero]))).resolve_left nonzero
    have eqr : r = (-s*u^2)/(q^2) := by
      apply (eq_div_iff (by positivity : (q^2 : ℝ) ≠ 0)).2
      linear_combination third
    have residual : q^7*(q*(r^2-u*v) + s*(b)) = s^2*((q^2-q*u)^2+(s*u)^2)*((q^2+q*u)^2+(s*u)^2) := by
      simp only [eqa, eqb, eqc, eqp, eqv, eqr]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    exact (by positivity : s^2*((q^2-q*u)^2+(s*u)^2)*((q^2+q*u)^2+(s*u)^2) ≠ 0) (residual.symm.trans (by rw [row1,mul_zero]))

end
end Ericksen.OneTwist
