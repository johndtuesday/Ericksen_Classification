import Ericksen.KillingTangentRelations
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section
set_option maxHeartbeats 1800000

/-- Pointwise elimination for the last principal label. The first variation gives
the cubic relation; its normal variation is incompatible with six nonzero bends. -/
theorem tangent_last_elimination {B : Vec 6} {Z : V}
    (nz : ∀ k,B k≠0) (rows : tangentKillingRows 2 B Z) :
    let D := fun k=>netNormalizedTable B Z k 2
    tangentFirst 2 B=0 ∧ (tangentFirstRate 2 B D=0 → tangentSecond 2 B=0) ∧
      (tangentSecond 2 B=0 → tangentSecondRate 2 B D=0 → False) := by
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
  have kernel (k : Fin 6) : r*netNormalizedTable B Z k 0 + u*netNormalizedTable B Z k 1=0 := by
    have h:=rows k
    rw [Fin.sum_univ_three] at h
    change r*netNormalizedTable B Z k 0 + u*netNormalizedTable B Z k 1 + 0*netNormalizedTable B Z k 2=0 at h
    simpa only [zero_mul,zero_add,add_zero] using h
  have row0 : r*(v*(p+q)) + u*(b+3*p*r-(p+q)*(r+s)) = 0 := kernel 0
  have row1 : r*(-u*(r+s)) + u*(r^2-u*v) = 0 := kernel 1
  have row2 : r*(c+(p-2*q)*(u+v)+3*q*v) + u*(-s*(p+q)) = 0 := kernel 2
  have row4 : r*(a-3*r*v+3*v*(r+s)-(u+v)*(r+s)) + u*(-s^2+p*q) = 0 := kernel 4
  have row5 : r*(v^2+p*q) + u*(a) = 0 := kernel 5
  have first : r*s + u*v = 0 := by
    have product : (-u)*(r*s + u*v)=0 := by linear_combination row1
    exact (mul_eq_zero.mp product).resolve_left (by simpa using hu)
  have eqs : s = (-u*v)/(r) := by
    apply (eq_div_iff (by positivity : (r : ℝ) ≠ 0)).2
    linear_combination first
  have eqb : b = (-2*p*r*u - p*r*v + p*s*u + q*r*u - q*r*v + q*s*u)/(u) := by
    apply (eq_div_iff (by positivity : (u : ℝ) ≠ 0)).2
    linear_combination row0
  have eqc : c = (-p*r*u - p*r*v + p*s*u + 2*q*r*u - q*r*v + q*s*u)/(r) := by
    apply (eq_div_iff (by positivity : (r : ℝ) ≠ 0)).2
    linear_combination row2
  have eqa : a = (-p*q*u + r^2*u + r^2*v + r*s*u - 2*r*s*v + s^2*u)/(r) := by
    apply (eq_div_iff (by positivity : (r : ℝ) ≠ 0)).2
    linear_combination row4
  let dp := -p^2-u*v
  let dr := b
  let dq := q^2-r*s
  let du := c
  let ds := q*(r+s)
  let dv := -p*(u+v)
  refine ⟨first, ?_, ?_⟩
  · intro h
    change dr*s+r*ds+(du*v+u*dv) = 0 at h
    change r*r*q-u*u*p = 0
    have identity : dr*s+r*ds+(du*v+u*dv) = (1)*(r*r*q-u*u*p) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqs]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    linarith only [identity,h]
  · intro second derivative
    change r*r*q-u*u*p = 0 at second
    change (dr*r+r*dr)*q+r*r*dq-((du*u+u*du)*p+u*u*dp) = 0 at derivative
    have eqq : q = (p*u^2)/(r^2) := by
      apply (eq_div_iff (by positivity : (r^2 : ℝ) ≠ 0)).2
      linear_combination second
    have identity : r^2*((dr*r+r*dr)*q+r*r*dq-((du*u+u*du)*p+u*u*dp)) = (u*(r^2 + u^2))*(-p^2*u + r^2*v) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqs, eqq]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    have nonzero : (u*(r^2 + u^2)) ≠ 0 := by positivity
    have third : -p^2*u + r^2*v = 0 := (mul_eq_zero.mp (identity.symm.trans (by rw [derivative,mul_zero]))).resolve_left nonzero
    have eqv : v = (p^2*u)/(r^2) := by
      apply (eq_div_iff (by positivity : (r^2 : ℝ) ≠ 0)).2
      linear_combination third
    have residual : r^7*(r*(v^2+p*q) + u*(a)) = u^2*((r^2-p*u)^2+(p*r)^2)*((r^2+p*u)^2+(p*r)^2) := by
      simp only [eqa, eqb, eqc, eqs, eqq, eqv]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    exact (by positivity : u^2*((r^2-p*u)^2+(p*r)^2)*((r^2+p*u)^2+(p*r)^2) ≠ 0) (residual.symm.trans (by rw [row5,mul_zero]))

end
end Ericksen.OneTwist
