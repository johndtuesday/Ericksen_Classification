import Ericksen.PairedLeafElimination

namespace Ericksen.Variable
open Set Filter Topology
noncomputable section

/-- The mixed Gram entries on a cylindrical orbit force both radial shifts
to have zero derivative, including when one of the two angular rates vanishes. -/
theorem cylinder_shifts_fixed {R k d a b θ Z : ℝ} (pos : 0<R) (ind : k*b-d*a≠0)
    (one : k*(R^2*θ)+a*Z=0) (two : d*(R^2*θ)+b*Z=0) : θ=0 ∧ Z=0 := by
  constructor
  · apply (mul_eq_zero.mp (show ((k*b-d*a)*R^2)*θ=0 by linear_combination b*one-a*two)).resolve_left
    exact mul_ne_zero ind (pow_ne_zero 2 pos.ne')
  · exact (mul_eq_zero.mp (show (k*b-d*a)*Z=0 by linear_combination k*two-d*one)).resolve_left ind

/-- From the unintegrated volume equation, the measured radial eigenvalue,
and the tangential trace in B.16, the repeated stretch is constant on the
whole connected positive-radius interval. -/
theorem cylinder_radial_return {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {R u : ℝ→ℝ} {x k d a b : ℝ} (mark : x∈I)
    (laws : ∀ r∈I,0<r ∧ 0<R r ∧ DifferentiableAt ℝ R r ∧
      R r*deriv R r*(k*b-d*a)=r ∧ (deriv R r)^2=(u r)⁻¹ ∧
      (k^2*(R r)^2+a^2)/r^2+d^2*(R r)^2+b^2=(u r)⁻¹+(u r)^2) :
    ∀ r∈I,u r=k*b-d*a := by
  let A:=(k*b-d*a)⁻¹
  have det : k*b-d*a≠0:=by
    intro zero;have h:=(laws x mark).2.2.2.1;rw [zero,mul_zero] at h
    exact (laws x mark).1.ne' h.symm
  have nz : A≠0:=inv_ne_zero det
  have vol (r : ℝ) (hr : r∈I) : R r*deriv R r=A*r:=by
    apply mul_right_cancel₀ det
    rw [(laws r hr).2.2.2.1];dsimp [A];field_simp
  let c:=R x^2-A*x^2
  have orbit (r : ℝ) (hr : r∈I) : R r^2=A*r^2+c:=by
    have eq : R r^2-A*r^2=c:=by
      apply constant_on_interval (f:=fun y=>R y^2-A*y^2) op conn _ hr mark
      intro y hy
      convert (((laws y hy).2.2.1.hasDerivAt.pow 2).sub (((hasDerivAt_id y).pow 2).const_mul A)) using 1
      simp only [pow_one,id_eq,mul_one];linear_combination -2*vol y hy
    linarith
  have radial (r : ℝ) (hr : r∈I) : (u r)⁻¹=A^2*r^2/(A*r^2+c):=by
    rw [←orbit r hr,←(laws r hr).2.2.2.2.1]
    apply (eq_div_iff (pow_ne_zero 2 (laws r hr).2.1.ne')).mpr
    linear_combination (R r*deriv R r+A*r)*vol r hr
  have live : fderiv ℝ (fun r : ℝ=>r^2) x 1≠0:=by
    rw [←deriv_fderiv,deriv_pow];simpa using (laws x mark).1.ne'
  have zero:=cylinder_trace_obstruction (A:=A) (c:=c) (k:=k) (a:=a) (b:=b) (d:=d)
    nz (continuousAt_id.pow 2) live (by
      filter_upwards [op.mem_nhds mark] with r hr
      simp only [id_eq]
      rw [←radial r hr,inv_inv,←orbit r hr]
      exact ⟨sq_pos_of_pos (laws r hr).1,sq_pos_of_pos (laws r hr).2.1,(laws r hr).2.2.2.2.2⟩)
  intro r hr
  have iden:=radial r hr
  rw [zero,add_zero] at iden
  have v : (u r)⁻¹=A:=by rw [iden];field_simp [nz,(laws r hr).1.ne'] <;> ring
  exact inv_injective v

/-- The transverse phase of a unit director on the cylinder has no angular
or axial derivative when its divergence and tangent acceleration vanish. -/
theorem cylinder_helix_angle {r φ p z : ℝ} (pr : 0<r)
    (div : -Real.sin φ/r*p+Real.cos φ*z=0)
    (acc : Real.cos φ/r*p+Real.sin φ*z=0) : p=0 ∧ z=0 := by
  field_simp [pr.ne'] at div acc
  have trig:=Real.sin_sq_add_cos_sq φ
  constructor
  · linear_combination -Real.sin φ*div+Real.cos φ*acc-p*trig
  · apply (mul_eq_zero.mp (show r*z=0 by linear_combination Real.cos φ*div+Real.sin φ*acc-r*z*trig)).resolve_left pr.ne'

end
end Ericksen.Variable
