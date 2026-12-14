import Ericksen.CalibratedAngularPressure
import Ericksen.LongitudeRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Matrix

/-- Cartesian meridian Hessian entries of a twice continuously
differentiable scalar commute at the mark. -/
theorem longitude_mixed_partials {ψ : P → ℝ} {q : P} (cp : ContDiffAt ℝ 2 ψ q) (i j : Fin 2) :
    partial₂ i (partial₂ j ψ) q=partial₂ j (partial₂ i ψ) q := by
  have dd := (cp.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have both (a b : Fin 2) : partial₂ a (partial₂ b ψ) q=fderiv ℝ (fderiv ℝ ψ) q (basisVector a) (basisVector b) := by
    unfold partial₂
    rw [fderiv_clm_apply dd (differentiableAt_const (basisVector b))]
    simp
  rw [both,both]
  exact cp.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Expand a meridian derivative in its two Cartesian coordinate directions. -/
theorem longitude_derivative_coordinates (ψ : P → ℝ) (q v : P) :
    fderiv ℝ ψ q v=v 0*partial₂ 0 ψ q+v 1*partial₂ 1 ψ q := by
  have split : v=v 0 • basisVector 0+v 1 • basisVector 1 := by ext i; fin_cases i <;> simp [basisVector]
  conv_lhs => rw [split,map_add,map_smul,map_smul]
  rfl

/-- Differentiating a constant Euler reading gives both linear
constraints on the physical meridian Hessian. -/
theorem longitude_euler_hessian {ψ : P → ℝ} {q : P} {c : ℝ} (cp : ContDiffAt ℝ 2 ψ q)
    (euler : ∀ᶠ y in 𝓝 q,fderiv ℝ ψ y y=c) (i : Fin 2) :
    q 0*partial₂ i (partial₂ 0 ψ) q+q 1*partial₂ i (partial₂ 1 ψ) q= -partial₂ i ψ q := by
  let pr (j : Fin 2) := (ContinuousLinearMap.proj j : P →L[ℝ] ℝ)
  have eq : (fun y : P => y 0*partial₂ 0 ψ y+y 1*partial₂ 1 ψ y) =ᶠ[𝓝 q] fun _ => c :=
    euler.mono fun y h => (longitude_derivative_coordinates ψ y y).symm.trans h
  have d := ((pr 0).hasFDerivAt.mul (longitude_partial_diff cp 0).hasFDerivAt).add
    ((pr 1).hasFDerivAt.mul (longitude_partial_diff cp 1).hasFDerivAt)
  have z := DFunLike.congr_fun (d.fderiv.symm.trans (eq.fderiv_eq.trans (fderiv_const_apply (𝕜:=ℝ) (x:=q) c))) (basisVector i)
  fin_cases i <;> simp [pr,partial₂,basisVector] at z ⊢ <;> linarith only [z]

/-- Expanding the forward pressure current in a scaled meridian gives
the radial three-dimensional weight and both diagonal Hessian entries. -/
theorem calibrated_pressure_expansion {ψ : P → ℝ} {q : P} (cp : ContDiffAt ℝ 2 ψ q) (a : ℝ) :
    partial₂ 0 (meridionalFluxDensity (fun y => a*y 0) ψ 0) q+
    partial₂ 1 (meridionalFluxDensity (fun y => a*y 0) ψ 1) q=
    a^2*q 0*(3*(q 0*partial₂ 0 ψ q)+(q 0)^2*(partial₂ 0 (partial₂ 0 ψ) q+partial₂ 1 (partial₂ 1 ψ) q)) := by
  let pr := (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ)
  have col (i : Fin 2) : partial₂ i (meridionalFluxDensity (fun y => a*y 0) ψ i) q=
      (basisVector i 0)*3*a^2*(q 0)^2*partial₂ i ψ q+a^2*(q 0)^3*partial₂ i (partial₂ i ψ) q := by
    have da := pr.hasFDerivAt (x:=q) |>.const_mul a
    have row := (pr.hasFDerivAt.mul (da.mul da)).mul (longitude_partial_diff cp i).hasFDerivAt
    unfold partial₂ meridionalFluxDensity
    simp only [pow_two]
    rw [show fderiv ℝ (fun y : P => y 0*(a*y 0*(a*y 0))*partial₂ i ψ y) q=_ from row.fderiv]
    simp [pr,partial₂]; ring_nf; rfl
  rw [col,col]
  simp [basisVector]; ring

/-- The inclination ODE is a pointwise consequence of the two Euler
Hessian equations and the calibrated pressure equation. -/
theorem longitude_axial_jet {ψ : P → ℝ} {q : P} {c h : ℝ} (hr : 0<q 0) (cp : ContDiffAt ℝ 2 ψ q)
    (eu : ∀ᶠ y in 𝓝 q,fderiv ℝ ψ y y=c)
    (pr : 3*(q 0*partial₂ 0 ψ q)+(q 0)^2*(partial₂ 0 (partial₂ 0 ψ) q+partial₂ 1 (partial₂ 1 ψ) q)=h) :
    (1+(q 1/q 0)^2)*((q 0)^2*partial₂ 1 (partial₂ 1 ψ) q) =
      (h-2*c)+(q 1/q 0)*(q 0*partial₂ 1 ψ q) := by
  have e := (longitude_derivative_coordinates ψ q q).symm.trans eu.self_of_nhds
  have e₀ := longitude_euler_hessian cp eu 0
  have e₁ := longitude_euler_hessian cp eu 1
  rw [longitude_mixed_partials cp 1 0] at e₁
  field_simp [hr.ne']
  linear_combination (norm:=ring_nf) (q 0)^3*(pr - q 0*e₀ + q 1*e₁ - 2*e)

end
end Ericksen.Plane
