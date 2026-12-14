import Ericksen.AnalyticQuotientReadings

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase RadialLift Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The first invariant bounds the actual radial height derivative and
the contribution of the common-phase gradient before any radius is fixed. -/
theorem bounds_of_trace_reading {R Z ψ : P → ℝ} {κ u τ : ℝ} {y : P}
    (fixed : traceReading R Z ψ κ u y = τ) :
    0 ≤ τ ∧ |partial₂ 0 Z y| ≤ Real.sqrt τ ∧
      (R y*u)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2) ≤ τ := by
  have rad := sq_nonneg (partial₂ 0 R y)
  have az := sq_nonneg (partial₂ 1 R y)
  have angle := sq_nonneg (R y*κ/y 0)
  have mix := mul_nonneg (sq_nonneg (R y*u)) (add_nonneg (sq_nonneg (partial₂ 0 ψ y)) (sq_nonneg (partial₂ 1 ψ y)))
  have zz := sq_nonneg (partial₂ 1 Z y)
  unfold traceReading at fixed
  have bound : (partial₂ 0 Z y)^2 ≤ τ := by linarith only [fixed,rad,az,angle,mix,zz]
  have pos := (sq_nonneg _).trans bound
  refine ⟨pos,?_,?_⟩
  · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    simpa only [sq_abs,Real.sq_sqrt pos] using bound
  · linarith only [fixed,rad,az,angle,zz,sq_nonneg (partial₂ 0 Z y)]

/-- After R=ar the measured trace gives the global C/r phase bound
with the explicit constant sqrt(τ)/(a |u|). -/
theorem phase_bound_of_trace_and_scale {R Z ψ : P → ℝ} {κ u τ a : ℝ}
    (ha : 0 < a) (hu : u ≠ 0) (scale : ∀ y : P, 0 < y 0 → R y=a*y 0)
    (fixed : ∀ y : P, 0 < y 0 → traceReading R Z ψ κ u y=τ) :
    halfPlaneGradientBound ψ (Real.sqrt τ/(a*|u|)) := by
  intro y hy
  have H := bounds_of_trace_reading (fixed y hy)
  have bound := H.2.2
  rw [scale _ hy] at bound
  rw [Fin.sum_univ_two,div_div,div_pow,Real.sq_sqrt H.1]
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos (mul_pos ha (abs_pos.mpr hu)) hy))).mpr
  rw [mul_pow,mul_pow,sq_abs]
  change ((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2)*_ ≤ τ
  calc _ = (a*y 0*u)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2) := by ring
       _ ≤ τ := bound

/-- For a globally developed real analytic quotient, the original
physical incompressibility, one local spatial trace, and local forward
pressure and speed readings give listed F5 at any regular marked point.
Volume, both derivative bounds, and Cartesian closedness are derived. -/
theorem listed_of_developed_quotient {c : Chart} {q : V} {R Z ψ : P → ℝ} {G T κ u k τ : ℝ}
    (inc : incompressible c) (hr : 0 < q 0) (mark : F3.source q=c.base.coords)
    (g : G ≠ 0) (t : 0 < T) (hu : u ≠ 0)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0}) (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).trace=τ)
    {x v : P} (hx : 0 < x 0) (hv : 0 < v 0)
    (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y=0)
    (source : ∀ᶠ y in 𝓝 v, weightedFluxDivergence
      (scalarQuotientMobility (fun z => T*(R z)^2/(z 0)^2)) ψ y=k*y 0) :
    ∃ (a b : ℝ) (ha : 0 < a) (vol : a^2*κ*b=1),
      listedFamily c (.logCylinder a κ (u*(k/(2*(T*a^2)))) b 1 ha one_pos vol) := by
  have readings := global_readings_of_chart_germ hr mark inc.1 rr rz rp agree fixed
  have hi (y : P) (hy : 0 < y 0) := (bounds_of_trace_reading (readings y hy).2).2.1
  have dZ : DifferentiableOn ℝ Z {y | 0 < y 0} := fun y hy => (rz y hy).differentiableAt.differentiableWithinAt
  have area := fun y hy => (readings y hy).1
  obtain ⟨A,_,hA,_,_,rad⟩ := meridional_map_of_speed_patch g t.ne' rr dZ pos axis hi area hx patch
  have scale (y : P) (hy : 0 < y 0) : R y=A*y 0 := by
    have rep : y=![y 0,y 1] := by ext i; fin_cases i <;> rfl
    exact (congrArg R rep).trans (rad _ _ hy).1
  have grad := phase_bound_of_trace_and_scale hA hu scale (fun y hy => (readings y hy).2)
  have preg : ContDiffOn ℝ 2 ψ {y | 0 < y 0} := fun y hy => (rp y hy).contDiffAt.contDiffWithinAt
  have hC : 0 ≤ Real.sqrt τ/(A*|u|) := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA.le (abs_nonneg _))
  obtain ⟨a,b,ha,_,volume,shape⟩ := dependent_speed_log_profile g t hC rr dZ pos axis hi area hx patch
    preg grad (forward_source_of_germ hv rr rp source)
  let h := fun r : ℝ => Z ![r,0]
  let δ := u*ψ ![1,0]
  let σ := u*(k/(2*(T*a^2)))
  have params : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h := by
    apply agree.trans
    filter_upwards [(continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hr)] with p hp
    obtain ⟨R0,Z0,ψ0⟩ := shape (p 0) (p 2) hp
    unfold quotientPlacement cylinderProfile
    rw [R0,Z0,ψ0]
    apply congrArg (fun θ => cyl (a*p 0) θ (b*p 2+h (p 0)))
    dsimp [σ,δ]
    ring
  have reg : ContDiffAt ℝ 1 h (q 0) := by
    have line : ContDiff ℝ 1 (fun r : ℝ => (![r,0] : P)) := by
      apply contDiff_pi.mpr; intro i; fin_cases i <;> first | exact contDiff_id | exact contDiff_const
    exact (rz ![q 0,0] hr).contDiffAt.comp (f := fun r : ℝ => (![r,0] : P)) (q 0) line.contDiffAt
  refine ⟨a,b,ha,by linear_combination volume,?_⟩
  exact listed_of_incompressible_profile inc ha (by linear_combination volume) hr mark reg params fixed

end
end Ericksen.Plane.Meridian
