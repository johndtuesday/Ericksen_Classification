import Ericksen.MeridionalLogPhase
import Ericksen.F3Chart

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The cylindrical placement after radial scaling and logarithmic angular
development, with the remaining axial profile h. Here σ is measured in
target angle units. -/
def cylinderProfile (a κ σ b θ₀ : ℝ) (h : ℝ → ℝ) (q : V) : V :=
  cyl (a*q 0) (κ*q 1+σ*Real.log (q 0)+θ₀) (b*q 2+h (q 0))

/-- Columns of the parameter Jacobian referred to the unit radial,
circumferential and axial directions in the source. -/
def cylindricalGram (F : V → V) (q : V) : Mat :=
  let D := jac F q * F3.scaleColumns ((q 0)⁻¹)
  D.transpose*D


/-- The directional columns of the actual derivative, in the rotating
target frame, have residual radial-to-axial entry h'(r). -/
theorem cylinder_profile_jac (a κ σ b θ₀ : ℝ) (h : ℝ → ℝ) {q : V} (hr : 0 < q 0)
    (dh : DifferentiableAt ℝ h (q 0)) :
    jac (cylinderProfile a κ σ b θ₀ h) q * F3.scaleColumns ((q 0)⁻¹) =
      F3.rotation (κ*q 1+σ*Real.log (q 0)+θ₀) *
        !![a,0,0; a*σ,a*κ,0; deriv h (q 0),0,b] := by
  let pr := fun i : Fin 3 => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have rad := ((pr 0).hasFDerivAt (x := q)).const_mul a
  have angle := ((((pr 1).hasFDerivAt (x := q)).const_mul κ).add
    (((Real.hasDerivAt_log hr.ne').comp_hasFDerivAt q (pr 0).hasFDerivAt).const_mul σ)).add_const θ₀
  have height := (((pr 2).hasFDerivAt (x := q)).const_mul b).add
    (dh.hasDerivAt.comp_hasFDerivAt q (pr 0).hasFDerivAt)
  unfold cylinderProfile
  rw [F3.cylJac (fun y => a*y 0) (fun y => κ*y 1+σ*Real.log (y 0)+θ₀)
    (fun y => b*y 2+h (y 0)) q rad angle height,Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pr,F3.scaleColumns,Matrix.mul_apply,Fin.sum_univ_three,basisVector,hr.ne'] <;>
    field_simp <;> ring

/-- The actual source Gram tensor has trace a²+(aσ)²+(aκ)²+b²+h'² and
mixed radial–axial entry b h'. -/
theorem cylinder_profile_readings (a κ σ b θ₀ : ℝ) (h : ℝ → ℝ) {q : V} (hr : 0 < q 0)
    (dh : DifferentiableAt ℝ h (q 0)) :
    let C := cylindricalGram (cylinderProfile a κ σ b θ₀ h) q
    C.trace = a^2+(a*σ)^2+(a*κ)^2+b^2+(deriv h (q 0))^2 ∧
      C 0 2 = b*deriv h (q 0) := by
  dsimp only [cylindricalGram]
  rw [cylinder_profile_jac a κ σ b θ₀ h hr dh,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  constructor <;> simp [Matrix.trace,Matrix.diag,mul_apply,Fin.sum_univ_three] <;> ring

/-- A C² profile on the positive half-line with constant squared derivative
is affine. The slope is the derivative at radius one and may have either sign. -/
theorem affine_of_deriv_square {h : ℝ → ℝ} (reg : ContDiffOn ℝ 2 h (Ioi 0))
    (square : ∀ r : ℝ, 0 < r → (deriv h r)^2 = (deriv h 1)^2) :
    ∀ r : ℝ, 0 < r → h r = deriv h 1*(r-1)+h 1 := by
  have derivative (r : ℝ) (hr : 0 < r) : HasDerivAt h (deriv h r) r :=
    ((reg.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have slope (r : ℝ) (hr : 0 < r) : deriv h r = deriv h 1 := by
    by_cases hz : deriv h 1 = 0
    · have sq := square r hr
      simpa [hz] using sq
    · have dd (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv h) 0 t := by
        have nz : deriv h t ≠ 0 := by
          intro ht0
          have sq := square t ht
          rw [ht0] at sq
          exact (pow_ne_zero 2 hz) (by simpa using sq.symm)
        have smooth := (reg.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds ht)
        have d := (smooth.differentiableAt le_rfl).hasDerivAt
        have sq := d.pow 2
        have eq : (fun u : ℝ => (deriv h u)^2) =ᶠ[𝓝 t] fun _ => (deriv h 1)^2 :=
          (lt_mem_nhds ht).mono square
        have val := sq.unique ((hasDerivAt_const t ((deriv h 1)^2)).congr_of_eventuallyEq eq)
        have prod : deriv h t * deriv (deriv h) t = 0 := by simpa [mul_assoc] using val
        rw [(mul_eq_zero.mp prod).resolve_left nz] at d
        exact d
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun t ht => (dd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (dd t ht).deriv) hr (one_pos : (0 : ℝ) < 1)
  let F := fun t : ℝ => h t-deriv h 1*t
  have df (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    simpa [F,slope t ht] using (derivative t ht).sub ((hasDerivAt_id t).const_mul (deriv h 1))
  intro r hr
  have eq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := F)
    (fun t ht => (df t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (df t ht).deriv) hr (one_pos : (0 : ℝ) < 1)
  dsimp [F] at eq
  linarith only [eq]

/-- A fixed source trace for the physical cylindrical profile reduces the
last height freedom to one constant shear plus the translation of the origin. -/
theorem constant_trace_affine_height {a κ σ b θ₀ τ : ℝ} {h : ℝ → ℝ}
    (reg : ContDiffOn ℝ 2 h (Ioi 0))
    (trace : ∀ q : V, 0 < q 0 → (cylindricalGram (cylinderProfile a κ σ b θ₀ h) q).trace = τ) :
    ∀ r : ℝ, 0 < r → h r = deriv h 1*(r-1)+h 1 := by
  have row (r : ℝ) (hr : 0 < r) :=
    (cylinder_profile_readings a κ σ b θ₀ h (q := ![r,0,0]) hr
      ((reg.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num))).1
  apply affine_of_deriv_square reg
  intro r hr
  have atR := (row r hr).symm.trans (trace ![r,0,0] hr)
  have atOne := (row 1 one_pos).symm.trans (trace ![1,0,0] one_pos)
  change a^2+(a*σ)^2+(a*κ)^2+b^2+(deriv h r)^2 = τ at atR
  change a^2+(a*σ)^2+(a*κ)^2+b^2+(deriv h 1)^2 = τ at atOne
  linarith only [atR,atOne]

end
end Ericksen.Plane.Meridian
