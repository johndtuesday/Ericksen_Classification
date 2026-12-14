import Ericksen.PrincipalSpectrumReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The repeated root of a unit-determinant cubic with a double, nontriple
root, written directly in its two invariant coefficients. -/
def repeatedRootReading (v : Pair) : ℝ := (v 0*v 1-9)/(2*((v 0)^2-3*v 1))

/-- The invariant pair evaluated at spectrum (m,m,m⁻²). -/
def doubleInvariantReading (i : Fin 2) (m : ℝ) : ℝ := (![2*m+m⁻¹^2,m^2+2*m⁻¹] : Pair) i

/-- Recover the repeated stretch and its two invariant values. The
denominator is twice the squared gap to the simple stretch. -/
theorem double_root_from_invariants {m e : ℝ} {v : Pair} (prod : m*m*e=1)
    (s : v 0=m+m+e) (t : v 1=m*m+m*e+m*e) (gap : m≠e) :
    (v 0)^2-3*v 1=(e-m)^2 ∧ repeatedRootReading v=m ∧ e=m⁻¹^2 ∧
      ∀ i, v i=doubleInvariantReading i m := by
  have nz : m≠0 := by intro h; simp [h] at prod
  have inv : e=m⁻¹^2 := by field_simp [nz]; linear_combination prod
  have rad : (v 0)^2-3*v 1=(e-m)^2 := by rw [s,t]; ring
  refine ⟨rad,?_,inv,?_⟩
  · unfold repeatedRootReading; rw [rad,div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr gap.symm))),s,t]
    linear_combination 9*prod
  · intro i; fin_cases i
    · change v 0=2*m+m⁻¹^2; rw [s,inv]; ring
    · change v 1=m^2+2*m⁻¹; rw [t,inv]; field_simp [nz]; ring

/-- On the physical discriminant-zero stratum away from the triple
reading, both eigenvalues and the simple line are recovered pointwise
from the original invariants and strain. -/
theorem physical_double_root_readings {c : Chart} {y : V} (hy : y∈c.target)
    (vol : (spatialB c y).det=1) :
    let v:=tracePair (spatialB c y)
    let m:=repeatedRootReading v
    strainDiscriminant (v 0) (v 1)=0 → (∃ i,v i≠3) →
      0<m ∧ m≠1 ∧ m≠m⁻¹^2 ∧ (v 0)^2-3*v 1≠0 ∧ (∀ i,v i=doubleInvariantReading i m) ∧
      ∃ Q : Mat,Q.transpose*Q=1 ∧ BlockStress.conjugate Q (spatialB c y)=diagonal ![m,m,m⁻¹^2] := by
  intro v m disc away
  rcases principal_multiplicity_frame (spatialB c y) (by simp [spatialB,transpose_mul]) with ⟨Q,d,oq,h,inj⟩ | ⟨Q,a,b,oq,h⟩
  · obtain ⟨e,s,t⟩:=diagonal_spectral_readings oq h
    change strainDiscriminant (tracePair (spatialB c y) 0) (tracePair (spatialB c y) 1)=0 at disc
    rw [s,t,strain_discriminant_gaps (e.symm.trans vol)] at disc
    exact False.elim ((mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠1))))
      (pow_ne_zero _ (sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠2)))))
      (pow_ne_zero _ (sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠2))))) disc)
  obtain ⟨e,s,t⟩:=diagonal_spectral_readings oq h
  change v 0=a+a+b at s
  change v 1=a*a+a*b+a*b at t
  have prod : a*a*b=1 := e.symm.trans vol
  have gap : a≠b := by
    rintro rfl
    have zero : (a-1)*(a^2+a+1)=0 := by linear_combination prod
    have one : a=1 := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (by nlinarith [sq_nonneg (a+1/2)]))
    obtain ⟨i,ne⟩:=away; apply ne; fin_cases i <;> simp_all <;> norm_num at *
  obtain ⟨read,eq,inv,forms⟩:=double_root_from_invariants prod s t gap
  change m=a at eq
  rw [eq]
  have pos : 0<a := physical_principal_value_positive hy
    (fun zero=>by have un:=(principal_frame_row oq h 0).1; rw [zero] at un; simp [dot] at un)
    (principal_frame_row oq h 0).2
  refine ⟨pos,fun one=>gap (by rw [one] at prod ⊢;linarith),inv ▸ gap,read ▸ pow_ne_zero _ (sub_ne_zero.mpr gap.symm),forms,Q,oq,inv ▸ h⟩

/-- Smoothness of the repeated-root coordinate away from the triple
reading. Its inverse readings are smooth at every positive root. -/
theorem double_root_germ_smooth {I : V→Pair} {z : V} (sm : ContDiffAt ℝ ∞ I z)
    (gap : (I z 0)^2-3*I z 1≠0) :
    ContDiffAt ℝ ∞ (fun y=>repeatedRootReading (I y)) z := by
  have s:=contDiffAt_pi.mp sm 0; have t:=contDiffAt_pi.mp sm 1
  exact ((s.mul t).sub contDiffAt_const).div (contDiffAt_const.mul ((s.pow 2).sub (contDiffAt_const.mul t))) (mul_ne_zero (by norm_num) gap)

/-- Each invariant is a smooth function of a nonzero double root. -/
theorem double_invariant_smooth (i : Fin 2) {m : ℝ} (live : m≠0) : ContDiffAt ℝ ∞ (doubleInvariantReading i) m := by
  have inv := (contDiffAt_id (𝕜:=ℝ) (x:=m) (n:=∞)).inv live
  fin_cases i
  · exact (contDiffAt_const.mul contDiffAt_id).add (inv.pow 2)
  · exact (contDiffAt_id.pow 2).add (contDiffAt_const.mul inv)

end
end Ericksen.Variable
