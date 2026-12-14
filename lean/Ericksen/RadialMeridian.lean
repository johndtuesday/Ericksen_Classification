import Ericksen.RadialPhaseMobility

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase
noncomputable section

/-- Radial line derivative in the physical quotient coordinates. -/
theorem radial_line_derivative {Z : P → ℝ} {r z : ℝ}
    (d : DifferentiableAt ℝ Z ![r,z]) :
    HasDerivAt (fun t : ℝ => Z ![t,z]) (fderiv ℝ Z ![r,z] (basisVector 0)) r := by
  apply d.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

/-- Axial line derivative in the physical quotient coordinates. -/
theorem axial_line_derivative {Z : P → ℝ} {r z : ℝ}
    (d : DifferentiableAt ℝ Z ![r,z]) :
    HasDerivAt (fun t : ℝ => Z ![r,t]) (fderiv ℝ Z ![r,z] (basisVector 1)) z := by
  apply d.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

/-- On a positive-radius fibre the signed area equation fixes the axial
derivative and makes the axial coordinate affine on the entire line. -/
theorem area_axial_fibre {Z : P → ℝ} {r m : ℝ} (hr : 0 < r)
    (reg : ∀ z : ℝ, DifferentiableAt ℝ Z ![r,z])
    (area : ∀ z : ℝ, m*fderiv ℝ Z ![r,z] (basisVector 1) = r) :
    let b := Z ![r,1]-Z ![r,0]
    m*b = r ∧ ∀ z : ℝ, Z ![r,z] = b*z+Z ![r,0] := by
  let v := fderiv ℝ Z ![r,0] (basisVector 1)
  have hm : m ≠ 0 := by intro h; exact hr.ne (by simpa [h] using area 0)
  have constant (z : ℝ) : fderiv ℝ Z ![r,z] (basisVector 1) = v :=
    mul_left_cancel₀ hm ((area z).trans (area 0).symm)
  have d (z : ℝ) : HasDerivAt (fun t : ℝ => Z ![r,t]-v*t) 0 z := by
    have h := (axial_line_derivative (reg z)).sub ((hasDerivAt_id z).const_mul v)
    simpa [constant] using h
  have line (z : ℝ) : Z ![r,z] = v*z+Z ![r,0] := by
    have eq := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) z 0
    linarith only [eq]
  have secant : Z ![r,1]-Z ![r,0] = v := by rw [line 1]; ring
  dsimp only
  rw [secant]
  exact ⟨area 0,line⟩

/-- With an affine axial fibre at every positive radius, the global bound
on Z_r makes the slope independent of radius. The slope is recovered from
the section values at heights zero and one. -/
theorem bounded_fibre_slope {Z : P → ℝ} {B : ℝ}
    (reg : ∀ (r z : ℝ), 0 < r → DifferentiableAt ℝ Z ![r,z])
    (bound : ∀ (r z : ℝ), 0 < r → |fderiv ℝ Z ![r,z] (basisVector 0)| ≤ B)
    (line : ∀ (r z : ℝ), 0 < r →
      Z ![r,z] = (Z ![r,1]-Z ![r,0])*z+Z ![r,0]) :
    ∀ r : ℝ, 0 < r → Z ![r,1]-Z ![r,0] = Z ![1,1]-Z ![1,0] := by
  let b := fun t : ℝ => Z ![t,1]-Z ![t,0]
  have db (r : ℝ) (hr : 0 < r) := (radial_line_derivative (reg r 1 hr)).sub
    (radial_line_derivative (reg r 0 hr))
  have zero (r : ℝ) (hr : 0 < r) : deriv b r = 0 := by
    let p := deriv b r
    let q := fderiv ℝ Z ![r,0] (basisVector 0)
    have dp : HasDerivAt b p r := (db r hr).differentiableAt.hasDerivAt
    have slope (z : ℝ) : fderiv ℝ Z ![r,z] (basisVector 0) = p*z+q := by
      have eq : (fun t : ℝ => Z ![t,z]) =ᶠ[𝓝 r] fun t => b t*z+Z ![t,0] :=
        (lt_mem_nhds hr).mono fun t ht => line t z ht
      exact (radial_line_derivative (reg r z hr)).unique
        (((dp.mul_const z).add (radial_line_derivative (reg r 0 hr))).congr_of_eventuallyEq eq)
    by_contra hp
    have p_ne : p ≠ 0 := hp
    let z := (B+1-q)/p
    have hit : p*z+q = B+1 := by dsimp [z]; field_simp
    have limit := (abs_le.mp (bound r z hr)).2
    rw [slope,hit] at limit
    linarith
  intro r hr
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f := b) (fun t ht => (db t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => zero _ ht) hr (one_pos : (0 : ℝ) < 1)

/-- The radial area equation allows a constant in R². Its positive-side
axis limit fixes that constant. Positivity selects the radial scale R(1). -/
theorem scale_from_axis_area {R : ℝ → ℝ} {c : ℝ}
    (reg : DifferentiableOn ℝ R (Ioi 0)) (pos : ∀ r, 0 < r → 0 < R r)
    (axis : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0))
    (area : ∀ r, 0 < r → c*R r*deriv R r = r) :
    c*(R 1)^2 = 1 ∧ ∀ r, 0 < r → R r = R 1*r := by
  let offset := fun t : ℝ => c*(R t)^2-t^2
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt offset 0 t := by
    have dr := (reg.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    convert ((dr.pow 2).const_mul c).sub ((hasDerivAt_id t).pow 2) using 1
    simp only [Nat.cast_ofNat, id_eq, pow_one, Nat.reduceSub, mul_one]
    linarith only [area t ht]
  have same (t : ℝ) (ht : 0 < t) : offset t = offset 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
      (fun _ hx => (d _ hx).deriv) ht (one_pos : (0 : ℝ) < 1)
  have atAxis : Tendsto offset (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [offset] using ((tendsto_const_nhds (x := c)).mul (axis.pow 2)).sub
      ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow 2)
  have offsetZero : offset 1 = 0 := tendsto_nhds_unique tendsto_const_nhds (atAxis.congr'
    (by filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht; exact same t ht))
  have unit : c*(R 1)^2 = 1 := by simpa [offset,sub_eq_zero] using offsetZero
  refine ⟨unit,fun r hr => ?_⟩
  have sq : c*(R r)^2-r^2 = 0 := (same r hr).trans offsetZero
  have hc : c ≠ 0 := by intro h; simp [h] at unit
  apply (sq_eq_sq₀ (pos r hr).le (mul_pos (pos 1 one_pos) hr).le).mp
  apply mul_left_cancel₀ hc
  linear_combination sq - r^2 * (unit)

theorem radial_meridional_map {R : ℝ → ℝ} {Z : P → ℝ} {κ B : ℝ}
    (dR : DifferentiableOn ℝ R (Ioi 0)) (dZ : DifferentiableOn ℝ Z {y | 0 < y 0})
    (pos : ∀ r, 0 < r → 0 < R r) (axis : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ (r z : ℝ), 0 < r → |fderiv ℝ Z ![r,z] (basisVector 0)| ≤ B)
    (area : ∀ (r z : ℝ), 0 < r → κ*R r*deriv R r*fderiv ℝ Z ![r,z] (basisVector 1) = r) :
    ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ κ*a^2*b = 1 ∧
      ∀ r : ℝ, 0 < r → R r = a*r ∧ ∀ z : ℝ, Z ![r,z] = b*z+Z ![r,0] := by
  let b := Z ![1,1]-Z ![1,0]
  have dz (r z : ℝ) (hr : 0 < r) : DifferentiableAt ℝ Z ![r,z] :=
    dZ.differentiableAt ((isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hr)
  have fibre (r : ℝ) (hr : 0 < r) := area_axial_fibre hr (fun z => dz r z hr) (fun z => area r z hr)
  have slopes (r : ℝ) (hr : 0 < r) : Z ![r,1]-Z ![r,0] = b :=
    bounded_fibre_slope dz bound (fun t z ht => (fibre t ht).2 z) r hr
  have ode (r : ℝ) (hr : 0 < r) : (κ*b)*R r*deriv R r = r := by
    have eq := (fibre r hr).1
    rw [slopes r hr] at eq
    linear_combination eq
  obtain ⟨unit,scale⟩ := scale_from_axis_area dR pos axis ode
  refine ⟨R 1,b,pos 1 one_pos,?_,by linear_combination unit,fun r hr => ⟨scale r hr,?_⟩⟩
  · intro h
    simp [h] at unit
  · intro z
    have eq := (fibre r hr).2 z
    rwa [slopes r hr] at eq

end
end Ericksen.Plane.Meridian
