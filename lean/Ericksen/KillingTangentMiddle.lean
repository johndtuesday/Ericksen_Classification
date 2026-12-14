import Ericksen.KillingTangentRelations
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section
set_option maxHeartbeats 1800000

/-- Pointwise elimination for the middle principal label. The first variation gives
the cubic relation; its normal variation is incompatible with six nonzero bends. -/
theorem tangent_middle_elimination {B : Vec 6} {Z : V}
    (nz : ∀ k,B k≠0) (rows : tangentKillingRows 1 B Z) (cubic : netCubic B Z=0) :
    let D := fun k=>netNormalizedTable B Z k 1
    tangentFirst 1 B=0 ∧ (tangentFirstRate 1 B D=0 → tangentSecond 1 B=0) ∧
      (tangentSecond 1 B=0 → tangentSecondRate 1 B D=0 → False) := by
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
  have kernel (k : Fin 6) : p*netNormalizedTable B Z k 0 + v*netNormalizedTable B Z k 2=0 := by
    have h:=rows k
    rw [Fin.sum_univ_three] at h
    change p*netNormalizedTable B Z k 0 + 0*netNormalizedTable B Z k 1 + v*netNormalizedTable B Z k 2=0 at h
    simpa only [zero_mul,zero_add,add_zero] using h
  have row0 : p*(v*(p+q)) + v*(-p^2-u*v) = 0 := kernel 0
  have row1 : p*(-u*(r+s)) + v*(b) = 0 := kernel 1
  have row2 : p*(c+(p-2*q)*(u+v)+3*q*v) + v*(q^2-r*s) = 0 := kernel 2
  have row3 : p*(-u^2+r*s) + v*(c) = 0 := kernel 3
  have row4 : p*(a-3*r*v+3*v*(r+s)-(u+v)*(r+s)) + v*(q*(r+s)) = 0 := kernel 4
  have first : p*q - u*v = 0 := by
    have product : (v)*(p*q - u*v)=0 := by linear_combination row0
    exact (mul_eq_zero.mp product).resolve_left (by simpa using hv)
  have eqq : q = (u*v)/(p) := by
    apply (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).2
    linear_combination first
  have eqb : b = (p*u*(r + s))/(v) := by
    apply (eq_div_iff (by positivity : (v : ℝ) ≠ 0)).2
    linear_combination row1
  have eqc : c = (-p*(r*s - u^2))/(v) := by
    apply (eq_div_iff (by positivity : (v : ℝ) ≠ 0)).2
    linear_combination row3
  have eqa : a = (p*r*u + p*r*v + p*s*u - 2*p*s*v - q*r*v - q*s*v)/(p) := by
    apply (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).2
    linear_combination row4
  let dp := b+3*p*r-(p+q)*(r+s)
  let dr := r^2-u*v
  let dq := -s*(p+q)
  let du := r*(u+v)
  let ds := -s^2+p*q
  let dv := a
  refine ⟨first, ?_, ?_⟩
  · intro h
    change dp*q+p*dq-(du*v+u*dv) = 0 at h
    change p*p*s+v*v*r = 0
    have identity : dp*q+p*dq-(du*v+u*dv) = (-1)*(p*p*s+v*v*r) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqq]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    linarith only [identity,h]
  · intro second derivative
    change p*p*s+v*v*r = 0 at second
    change (dp*p+p*dp)*s+p*p*ds+((dv*v+v*dv)*r+v*v*dr) = 0 at derivative
    have eqs : s = (-r*v^2)/(p^2) := by
      apply (eq_div_iff (by positivity : (p^2 : ℝ) ≠ 0)).2
      linear_combination second
    have identity : p^2*((dp*p+p*dp)*s+p*p*ds+((dv*v+v*dv)*r+v*v*dr)) = (v*(p^2 - v^2))*(p^2*u - r^2*v) := by
      simp only [dp, dr, dq, du, ds, dv, eqa, eqb, eqc, eqq, eqs]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    have distinct : p^2-v^2≠0 := by
      intro identical
      have cancel : p^2*(r+s)=0 := by linear_combination second + r*identical
      have sr : s = -r := by linarith only [(mul_eq_zero.mp cancel).resolve_left (pow_ne_zero 2 hp)]
      change (p+q)*a+(u+v)*b+(r+s)*c+(p-2*q)*(r+s)*(u+v)+3*q*s*v=0 at cubic
      have value : (p+q)*a+(u+v)*b+(r+s)*c+(p-2*q)*(r+s)*(u+v)+3*q*s*v=3*p*r*v := by
        simp only [eqa,eqb,sr]
        field_simp [hp,hv]
        ring
      exact (by positivity : 3*p*r*v≠0) (value.symm.trans cubic)
    have nonzero : (v*(p^2 - v^2)) ≠ 0 := by exact mul_ne_zero hv distinct
    have third : p^2*u - r^2*v = 0 := (mul_eq_zero.mp (identity.symm.trans (by rw [derivative,mul_zero]))).resolve_left nonzero
    have equ : u = (r^2*v)/(p^2) := by
      apply (eq_div_iff (by positivity : (p^2 : ℝ) ≠ 0)).2
      linear_combination third
    have residual : p^6*(p*(c+(p-2*q)*(u+v)+3*q*v) + v*(q^2-r*s)) = v*(p^4+(r*(p-v))^2)*(p^4+(r*(p+v))^2) := by
      simp only [eqa, eqb, eqc, eqq, eqs, equ]
      field_simp [hp, hr, hq, hu, hs, hv]
      ring
    exact (by positivity : v*(p^4+(r*(p-v))^2)*(p^4+(r*(p+v))^2) ≠ 0) (residual.symm.trans (by rw [row2,mul_zero]))

end
end Ericksen.OneTwist
