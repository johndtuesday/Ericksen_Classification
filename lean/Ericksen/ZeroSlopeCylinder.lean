import Ericksen.LocalDiagonalHeight

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- Local rigidity suffices once the phase is constant. This result needs
only C¹ radius and height germs, true incompressibility and a fixed spectrum.
It records the spectral label and the height intercept in the given poses. -/
theorem diagonal_of_phase_flat_germ {d : Vec 3} (s : BasedFrame d)
    {q : V} {R Z ψ : P → ℝ} {κ u θ : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hk : κ≠0) (pos : 0<R (radiusHeight q))
    (rr : ContDiffAt ℝ 1 R (radiusHeight q)) (rz : ContDiffAt ℝ 1 Z (radiusHeight q))
    (flat : ψ =ᶠ[𝓝 (radiusHeight q)] fun _ => θ)
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ u) :
    ∃ (i : Fin 3) (a b h : ℝ) (ha : 0<a) (vol : a^2*κ*b=1), (κ*a)^2=d i ∧
      (R =ᶠ[𝓝 (radiusHeight q)] fun y => a*y 0) ∧
      (Z =ᶠ[𝓝 (radiusHeight q)] fun y => b*y 1+h) ∧
      listedFamily s.chart (.logCylinder a κ 0 b 1 ha one_pos vol) := by
  let x := radiusHeight q
  obtain ⟨i,a,ha,idx,rad⟩ := phase_flat_radius_germ s hr mark hk pos rr rz flat agree
  let b := (a^2*κ)⁻¹
  have vol : a^2*κ*b=1 := mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha.ne') hk)
  have hb : b≠0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne') hk)
  have fixed : ∀ᶠ y in 𝓝 s.point,(spatialB s.chart y).trace=(diagonal d).trace := by
    filter_upwards [s.frame] with y f
    rw [f.2.2.1]; exact OrbitPair.trace_orthogonal _ _ f.2.1
  have rp : ContDiffAt ℝ 1 ψ x := contDiffAt_const.congr_of_eventuallyEq flat
  have readings := quotient_readings_germ hr mark s.inc.1 rr rz rp agree fixed
  let e := partial₂ 0 Z x
  let c := Z x-e*x 0-b*x 1
  have height := flat_phase_height_germ (x:=x) hr rz rad flat readings
  let h := fun r : ℝ => e*r+c
  have pr := radiusHeight.continuous.continuousAt (x:=q)
  have profile : placed s.chart ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ 0 b (u*θ) h := by
    filter_upwards [agree,pr.eventually rad,pr.eventually flat,pr.eventually height] with p ag r f z
    have coord : radiusHeight p=![p 0,p 2] := by ext j;fin_cases j <;> rfl
    change Z (radiusHeight p)=e*(p 0)+b*(p 2)+c at z
    rw [coord] at r f z
    rw [ag]; simp only [quotientPlacement,cylinderProfile,zero_mul,add_zero,r,f,z]
    apply congrArg (cyl (a*p 0) (κ*p 1+u*θ))
    change e*p 0+b*p 2+c=b*p 2+(e*p 0+c); ring
  have dh : ContDiffAt ℝ 1 h (q 0) := (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have smooth : ∀ᶠ y in 𝓝 (F3.source q),DifferentiableAt ℝ (placed s.chart) y := by
    rw [mark]; filter_upwards [s.chart.openSource.mem_nhds s.chart.hasBase] with y hy
    exact (s.chart.smooth.contDiffAt (s.chart.openSource.mem_nhds hy)).differentiableAt (by simp)
  have closed := radial_axial_zero_of_closed (closed_source_gram_of_incompressible s.chart s.inc)
  have zero := constant_height_at_mark hr hb dh (polar_trace_of_spatial_germ hr mark profile fixed)
    smooth profile (mark ▸ closed)
  have hd : HasDerivAt h e (q 0) := by
    simpa [h] using (((hasDerivAt_id (q 0)).const_mul e).add_const c)
  have ez : e=0 := by simpa only [hd.deriv,deriv_const] using zero.deriv_eq
  refine ⟨i,a,b,c,ha,vol,idx,rad,?_,listed_of_incompressible_profile s.inc ha vol hr mark dh profile fixed⟩
  change (Z =ᶠ[𝓝 x] fun y => b*y 1+c)
  filter_upwards [height] with y eq
  change Z y=e*y 0+b*y 1+c at eq
  simpa [ez] using eq

/-- A zero physical forward pressure slope gives the actual diagonal F5
chart at the mark. The radius, height and phase formulas also hold on the
whole developed half-plane. No simple-spectrum assumption is required. -/
theorem zero_forward_slope_diagonal {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (slope : forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords=0) :
    ∃ (i : Fin 3) (a b h θ : ℝ) (ha : 0<a) (vol : a^2*(v/w)*b=1), ((v/w)*a)^2=d i ∧
      EqOn R (fun y => a*y 0) {y | 0<y 0} ∧ EqOn Z (fun y => b*y 1+h) {y | 0<y 0} ∧
      EqOn ψ (fun _ => θ) {y | 0<y 0} ∧ listedFamily s.chart (.logCylinder a (v/w) 0 b 1 ha one_pos vol) := by
  let x := radiusHeight q
  have hx : 0<x 0 := hr
  obtain ⟨θ,phase⟩ := constant_phase_of_zero_forward_slope s hr mark hw hv pos rr rz rp agree slope
  have flat : ψ =ᶠ[𝓝 x] fun _ => θ :=
    ((continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => phase hy
  obtain ⟨i,a,b,h,ha,vol,idx,rad,height,listed⟩ :=
    diagonal_of_phase_flat_germ s hr mark (div_ne_zero hv hw) pos (rr x hx).contDiffAt (rz x hx).contDiffAt flat agree
  have con : IsPreconnected {y : P | 0<y 0} :=
    (convex_halfSpace_gt (f:=fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).isPreconnected
  have line (j : Fin 2) (y : P) := (ContinuousLinearMap.proj j : P →L[ℝ] ℝ).analyticAt y
  exact ⟨i,a,b,h,θ,ha,vol,idx,rr.eqOn_of_preconnected_of_eventuallyEq (fun y _ => analyticAt_const.mul (line 0 y)) con hx rad,
    rz.eqOn_of_preconnected_of_eventuallyEq (fun y _ => (analyticAt_const.mul (line 1 y)).add analyticAt_const) con hx height,phase,listed⟩

/-- A single nonzero spatial principal twist forces nonzero forward slope
under the original developed two-rotation hypotheses. -/
theorem nonzero_forward_slope_of_twist {d : Vec 3} (s : BasedFrame d) (inj : Function.Injective d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (twist : ∃ i,principalTwist s.axes i s.point≠0) :
    forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords≠0 := by
  intro zero
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,listed⟩ := zero_forward_slope_diagonal s hr mark hw hv pos rr rz rp agree zero
  obtain ⟨j,hj⟩ := twist
  exact hj (listed_logCylinder_twists_at_mark s inj listed j)
end
end Ericksen.Plane.Meridian
