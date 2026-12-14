import Ericksen.PhysicalPhase

namespace Ericksen.Phase
noncomputable section
open Set Filter Topology Metric Local Frame

/-- Reciprocal of the target orbit speed times the dual horizontal covector
norm, evaluated using the squared speed and the target metric. -/
def reciprocalSpeedNorm (V : ℝ) (N : Sym) (b : P) : ℝ := (Real.sqrt (V*quad (inverseForm N) b))⁻¹

/-- The physical phase covector in the two measured quotient sections gives
the reciprocal phase amplitude used in the circle argument. -/
def Zoom.reciprocalAmplitude (q : Zoom) (z : P) := reciprocalSpeedNorm (q.V z) (q.N z) (q.b z)

/-- The scalar normalization of the physical reciprocal is exactly the
base phase amplitude, constant over the disk for each retained frame. -/
theorem normalized_reciprocal (q : Zoom) (p z : P) (pos : 0<q.m p) :
    reciprocalSpeedNorm (q.V z) (q.N z) (q.phase p z)=q.m p*q.reciprocalAmplitude z := by
  let a:=q.m p
  have sc : quad (inverseForm (q.N z)) (q.phase p z)=a⁻¹^2*quad (inverseForm (q.N z)) (q.b z) := by
    simp [quad,Zoom.phase,a]; ring
  unfold Zoom.reciprocalAmplitude reciprocalSpeedNorm
  rw [sc,←mul_assoc,mul_comm (q.V z),mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr pos).le,mul_inv_rev,inv_inv,mul_comm]
  
/-- The dual quadratic form of the measured log-cylinder plane is a sum
of two squares with a positive denominator. -/
theorem plane_dual_square {a M : ℝ} (pa : a≠0) (nm : M≠0) (K : ℝ) (e : P) :
    quad (inverseForm (planeMetric a M K)) e=((M*e 0-K*e 1)^2+e 1^2)/(a*M^2) := by
  have det : discr (planeMetric a M K)=a^2*M^2:=by simp [discr,planeMetric]; ring
  simp only [quad,inverseForm,det]; simp [planeMetric]; field_simp; ring

/-- Every nonzero limiting covector has a strictly positive dual squared
length in the target transverse F5 metric. -/
theorem plane_dual_positive {a M : ℝ} (pa : 0<a) (nm : M≠0) (K : ℝ) {e : P} (ne : e≠0) :
    0<quad (inverseForm (planeMetric a M K)) e := by
  rw [plane_dual_square pa.ne' nm]
  apply div_pos _ (mul_pos pa (sq_pos_of_ne_zero nm))
  have nn:=add_nonneg (sq_nonneg (M*e 0-K*e 1)) (sq_nonneg (e 1))
  apply lt_of_le_of_ne nn
  intro eq
  have h : e 1=0:=by nlinarith [sq_nonneg (M*e 0-K*e 1),sq_nonneg (e 1)]
  rw [h,mul_zero,sub_zero] at eq
  have zero : M*e 0=0:=by nlinarith
  have zz:=(mul_eq_zero.mp zero).resolve_left nm
  exact ne (by funext i; fin_cases i <;> assumption)

/-- At the logarithmic cylindrical tangent the reciprocal target norm
is exactly a fixed positive multiple of exponential log-radius. -/
theorem reciprocal_log_profile (V a M K : ℝ) (pv : 0<V) (pa : 0<a) (nm : M≠0) (e : P) (ne : e≠0) (l : ℝ) :
    reciprocalSpeedNorm V (Real.exp (2*l) • planeMetric a M K) e=
      reciprocalSpeedNorm V (planeMetric a M K) e *Real.exp l ∧
      0<reciprocalSpeedNorm V (planeMetric a M K) e := by
  let C:=planeMetric a M K
  let u:=Real.exp l
  have pu : 0<u:=Real.exp_pos _
  have pq:=plane_dual_positive pa nm K ne
  have sc : Real.exp (2*l) • planeMetric a M K=planeMetric (u^2*a) M K := by
    rw [two_mul,Real.exp_add]; unfold planeMetric; rw [smul_smul]; simp only [u,pow_two]
  have eq : quad (inverseForm (planeMetric (u^2*a) M K)) e=u⁻¹^2*quad (inverseForm C) e := by
    rw [plane_dual_square (mul_ne_zero (pow_ne_zero 2 pu.ne') pa.ne') nm,show quad (inverseForm C) e=_ from plane_dual_square pa.ne' nm K e]
    field_simp; exact Or.inl (by ring)
  refine ⟨?_,inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos pv pq))⟩
  unfold reciprocalSpeedNorm
  rw [sc,eq,←mul_assoc,mul_comm V,mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr pu).le,mul_inv_rev,inv_inv]

end
end Ericksen.Phase
