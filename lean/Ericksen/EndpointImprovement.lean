import Ericksen.LogRangeChoice

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
noncomputable section

/-- If the mean of the regularized log is separated from its endpoint log,
the upper-level estimate for the negative phase raises the lower bound on
the three-quarter ball. The input sign and mean conditions are local. -/
theorem improve_lower_endpoint {u : Space → ℝ} (c : Space) {r a δ T J M : ℝ}
    (hr : 0 < r) (hd : 0 < δ) (hT : 0 < T) (hM : 0 ≤ M)
    (scale : 2*J*Real.sqrt (M*volume.real (fiveBall 1)) ≤ T)
    (loc : ∀ k : ℝ, LocallyIntegrable (fun p => (max ((-u p)-k) 0)^2))
    (upper : ∀ k Q : ℝ, 0 ≤ Q → excessMass (-u) c r k ≤ Q →
      ∀ᵐ p : Space, p ∈ ellipticBall c (3*r/4) → -u p ≤ k+J*Real.sqrt (Q/r^5))
    (lb : ∀ᵐ x : Space, x ∈ ellipticBall c r → a ≤ u x)
    (m : ℝ)
    (variance : IntegrableOn (fun x => (Real.log (u x-a+δ)-m)^2) (ellipticBall c r) ∧
      (∫ x in ellipticBall c r, (Real.log (u x-a+δ)-m)^2) / volume.real (ellipticBall c r) ≤ M)
    (large : Real.log (2*δ)+T ≤ m) :
    ∀ᵐ x : Space, x ∈ ellipticBall c (3*r/4) → a+δ/2 ≤ u x := by
  let B := ellipticBall c r
  let ω := volume.real (fiveBall 1)
  let f := fun x => (Real.log (u x-a+δ)-m)^2
  let k := -a-δ
  let Q := (δ/T)^2*(M*ω)*r^5
  have op : 0 < ω := fiveBall_unit_volume_pos
  have bp : 0 < volume.real B := by rw [ellipticBall_volume c hr]; exact mul_pos op (pow_pos hr _)
  have qp : 0 ≤ Q := by dsimp only [Q]; positivity
  have meas : MeasurableSet B := by
    apply IsOpen.measurableSet; unfold B ellipticBall fiveLength radius; apply isOpen_lt <;> fun_prop
  have base : excessMass (-u) c r k ≤ Q := by
    have pt : ∀ᵐ x ∂volume.restrict B, (max ((-u x)-k) 0)^2 ≤ (δ/T)^2*f x := by
      apply (ae_restrict_iff' meas).mpr
      exact lb.mono fun x hx mem => lower_excess_log_comparison (hx mem) hd hT large
    calc
      _ ≤ ∫ x in B, (δ/T)^2*f x := integral_mono_ae
        (integrableOn_ellipticBall (loc k) c hr) (variance.1.const_mul _) pt
      _ = (δ/T)^2*(∫ x in B, f x) := integral_const_mul ..
      _ ≤ (δ/T)^2*(M*volume.real B) := mul_le_mul_of_nonneg_left ((div_le_iff₀ bp).mp variance.2) (sq_nonneg _)
      _ = Q := by dsimp only [Q,B,ω]; rw [ellipticBall_volume c hr]; ring
  have root : Real.sqrt (Q/r^5) = (δ/T)*Real.sqrt (M*ω) := by
    dsimp only [Q]; rw [mul_div_cancel_right₀ _ (pow_pos hr 5).ne',Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg hd.le hT.le)]
  have small : J*Real.sqrt (Q/r^5) ≤ δ/2 := by
    rw [root]
    have cmp := mul_le_mul_of_nonneg_right scale (div_nonneg hd.le hT.le)
    rw [show T*(δ/T) = δ by field_simp] at cmp
    linarith only [cmp]
  filter_upwards [upper k Q qp base] with x hx mem
  have bd := hx mem
  dsimp only [k] at bd
  linarith

end
end Ericksen.Plane.RadialLift
