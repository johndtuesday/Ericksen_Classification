import Ericksen.AngularPressureReading

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- Signed area never permits R=0 at positive radius. On the connected
quotient its sign is therefore fixed by the physical value at one mark. -/
theorem radius_positive_of_mark {R Z : P → ℝ} {κ : ℝ} {x : P} (hx : 0 < x 0)
    (pos : 0 < R x) (ct : ContinuousOn R {y | 0 < y 0})
    (area : ∀ y : P, 0 < y 0 → areaReading R Z κ y=y 0) :
    ∀ y : P, 0 < y 0 → 0 < R y := by
  have conn : IsPreconnected {y : P | 0 < y 0} :=
    (convex_halfSpace_gt (f := fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).isPreconnected
  intro y hy
  by_contra h
  obtain ⟨z,hz,zero⟩ := conn.intermediate_value hy hx ct (show (0 : ℝ) ∈ Icc (R y) (R x) from ⟨le_of_not_gt h,pos.le⟩)
  have eq := area z hz
  simp only [areaReading,zero,mul_zero,zero_mul] at eq
  exact (ne_of_gt hz) eq.symm

/-- The angular column bounds R/r directly from the physical trace,
independently of any boundary extension. -/
theorem angular_radius_bound {R Z ψ : P → ℝ} {κ u τ : ℝ} (hκ : κ≠0) {y : P} (hy : 0<y 0)
    (fixed : traceReading R Z ψ κ u y=τ) : |R y| ≤ (Real.sqrt τ/|κ|)*y 0 := by
  have nonneg := (bounds_of_trace_reading fixed).1
  have H : (R y*κ/y 0)^2 ≤ τ := by
    unfold traceReading at fixed
    linarith only [fixed,sq_nonneg (partial₂ 0 R y),sq_nonneg (partial₂ 1 R y),
      mul_nonneg (sq_nonneg (R y*u)) (add_nonneg (sq_nonneg (partial₂ 0 ψ y)) (sq_nonneg (partial₂ 1 ψ y))),
      sq_nonneg (partial₂ 0 Z y),sq_nonneg (partial₂ 1 Z y)]
  have ab : |R y*κ/y 0| ≤ Real.sqrt τ := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by simpa only [sq_abs,Real.sq_sqrt nonneg] using H)
  rw [abs_div,abs_mul,abs_of_pos hy] at ab
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hκ)]
  exact (div_le_iff₀ hy).mp ab

theorem axis_limit_of_trace {R Z ψ : P → ℝ} {κ u τ : ℝ} (hκ : κ≠0)
    (fixed : ∀ y : P, 0<y 0 → traceReading R Z ψ κ u y=τ) :
    Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have upper : Tendsto (fun r : ℝ => (Real.sqrt τ/|κ|)*r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ct : Continuous (fun r : ℝ => (Real.sqrt τ/|κ|)*r) := continuous_const.mul continuous_id
    simpa using (ct.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  apply squeeze_zero_norm' _ upper
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact angular_radius_bound hκ hr (fixed ![r,0] hr)

/-- The pressure slope for a rotation with physical angular speed w is
w times the force paired with the unit-angle generator. -/
theorem rotation_pressure_rate (f : V → V) (y : V) (w : ℝ) :
    forceSlope f (axisRotation w) y=w*forceSlope f (axisRotation 1) y := by
  simp [forceSlope,axis_rotation_field,dot,Fin.sum_univ_three]
  ring

/-- Under a whole-half-plane analytic development, the original chart
equilibrium and local spatial trace suffice on the dependent-speed
branch. The angular rates are the physical signed w_g and w_c, and k₊
is measured directly from the source Gram force at the actual base. -/
theorem listed_of_physical_rotations {c : Chart} {q : V} {R Z ψ : P → ℝ} {w v τ : ℝ}
    (inc : incompressible c) (hr : 0 < q 0) (mark : F3.source q=c.base.coords)
    (hw : w ≠ 0) (hv : v ≠ 0) (pos : 0 < R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).trace=τ)
    {x : P} (hx : 0<x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian (w^2) (v^2) R y=0) :
    let k := forceSlope (placed c) (axisRotation w) c.base.coords
    ∃ (a b : ℝ) (ha : 0 < a) (vol : a^2*(v/w)*b=1),
      listedFamily c (.logCylinder a (v/w) (v*(k/(2*(v^2*a^2)))) b 1 ha one_pos vol) := by
  let κ := v/w
  have hκ : κ≠0 := div_ne_zero hv hw
  have readings := global_readings_of_chart_germ hr mark inc.1 rr rz rp agree fixed
  have globalPos := radius_positive_of_mark (x := radiusHeight q) hr pos rr.continuousOn (fun y hy => (readings y hy).1)
  have axis := axis_limit_of_trace hκ (fun y hy => (readings y hy).2)
  have source := forward_source_from_incompressible inc hr mark hκ hv rr rz rp agree (v^2)
  have scale : v^2/(κ*v) = w := by dsimp [κ]; field_simp [hv,hw]; ring
  have calibrated : v^2/(κ*v)*forceSlope (placed c) (axisRotation 1) c.base.coords =
      forceSlope (placed c) (axisRotation w) c.base.coords := by rw [scale]; exact (rotation_pressure_rate _ _ w).symm
  exact listed_of_developed_quotient inc hr mark (pow_ne_zero 2 hw) (sq_pos_of_ne_zero hv) hv rr rz rp
    globalPos axis agree fixed hx (show 0 < (radiusHeight q) 0 from hr) patch (calibrated ▸ source)

/-- For the project's actual based principal frame the local trace is a
consequence of its spectral decomposition. No independent pressure,
axis-boundary, gradient-growth or trace assumption is needed. -/
theorem listed_of_based_rotation_development {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0 < q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w ≠ 0) (hv : v ≠ 0) (pos : 0 < R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    {x : P} (hx : 0<x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian (w^2) (v^2) R y=0) :
    let k := forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords
    ∃ (a b : ℝ) (ha : 0 < a) (vol : a^2*(v/w)*b=1),
      listedFamily s.chart (.logCylinder a (v/w) (v*(k/(2*(v^2*a^2)))) b 1 ha one_pos vol) := by
  apply listed_of_physical_rotations s.inc hr mark hw hv pos rr rz rp agree (τ := (diagonal d).trace) _ hx patch
  filter_upwards [s.frame] with y hy
  rw [hy.2.2.1]
  exact OrbitPair.trace_orthogonal (s.axes y) (diagonal d) hy.2.1

end
end Ericksen.Plane.Meridian
