import Ericksen.MarkedTraceForce

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- A continuous real slope whose square is fixed near a mark cannot
switch signs arbitrarily close to that mark. This includes zero slope. -/
theorem locally_fixed_of_square {u : ℝ → ℝ} {r : ℝ} (cont : ContinuousAt u r)
    (square : ∀ᶠ t in 𝓝 r, (u t)^2 = (u r)^2) : u =ᶠ[𝓝 r] fun _ => u r := by
  by_cases zero : u r=0
  · filter_upwards [square] with t ht
    simpa [zero] using ht
  · have diff : u r ≠ -u r := fun h => zero (by linarith)
    have sep : ∀ᶠ t in 𝓝 r, u t ≠ -u r := cont.eventually (compl_singleton_mem_nhds diff)
    filter_upwards [square,sep] with t ht hn
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp ht).resolve_right hn

/-- Only a trace germ and C¹ regularity of the profile at the marked
positive radius are needed to freeze the residual slope locally. -/
theorem slope_germ_of_profile_trace {a κ σ b δ τ : ℝ} {h : ℝ → ℝ} {q : V}
    (hr : 0 < q 0) (reg : ContDiffAt ℝ 1 h (q 0))
    (trace : ∀ᶠ p in 𝓝 q, (cylindricalGram (cylinderProfile a κ σ b δ h) p).trace = τ) :
    deriv h =ᶠ[𝓝 (q 0)] fun _ => deriv h (q 0) := by
  have ct : ContinuousAt (deriv h) (q 0) := by
    exact ((reg.fderiv_right (m := 0) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  apply locally_fixed_of_square ct
  let γ := fun r : ℝ => (![r,q 1,q 2] : V)
  have line : Continuous γ := by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_id | exact continuous_const
  have base : γ (q 0) = q := by ext i; fin_cases i <;> rfl
  have alongLine : ∀ᶠ r in 𝓝 (q 0), (cylindricalGram (cylinderProfile a κ σ b δ h) (γ r)).trace = τ :=
    line.continuousAt.tendsto.eventually (by rwa [base])
  have ref := (cylinder_profile_readings a κ σ b δ h hr (reg.differentiableAt le_rfl)).1.symm.trans trace.self_of_nhds
  filter_upwards [alongLine,lt_mem_nhds hr,reg.eventually (by norm_num)] with r fixed pos smooth
  have atR := (cylinder_profile_readings a κ σ b δ h (q := γ r) pos (smooth.differentiableAt le_rfl)).1.symm.trans fixed
  change a^2+(a*σ)^2+(a*κ)^2+b^2+(deriv h r)^2 = τ at atR
  linarith only [atR,ref]

/-- If the radial derivative vanishes near the marked radius, the height
itself has a constant germ there. -/
theorem height_germ_of_zero_slope {h : ℝ → ℝ} {r : ℝ}
    (reg : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ h t) (zero : deriv h =ᶠ[𝓝 r] fun _ => 0) :
    h =ᶠ[𝓝 r] fun _ => h r := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (reg.and zero)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds r he)
  intro t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball r ε).isPreconnected
    (fun x hx => (sub hx).1.differentiableWithinAt) (fun x hx => (sub hx).2) ht (Metric.mem_ball_self he)

end
end Ericksen.Plane.Meridian
