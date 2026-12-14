import Ericksen.ListedCylinderTwists
import Ericksen.OpenPatchPhase

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- The signed meridional area and first invariant bound the radius ratio
from both sides, before any special dependence on r or z has been imposed. -/
theorem radius_ratio_of_area_trace {R Z ψ : P → ℝ} {κ u τ : ℝ} {y : P} (hy : 0<y 0)
    (pos : 0<R y) (hk : κ≠0) (area : areaReading R Z κ y=y 0) (trace : traceReading R Z ψ κ u y=τ) :
    0<τ ∧ 2/(|κ| *τ) ≤ R y/y 0 ∧ R y/y 0 ≤ Real.sqrt τ/|κ| := by
  let D := partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y
  have det : |D|≤τ/2 := by
    have spin := sq_nonneg (R y*κ/y 0)
    have phase := mul_nonneg (sq_nonneg (R y*u))
      (add_nonneg (sq_nonneg (partial₂ 0 ψ y)) (sq_nonneg (partial₂ 1 ψ y)))
    unfold traceReading at trace
    apply abs_le.mpr
    dsimp [D]
    constructor
    · nlinarith only [trace,spin,phase,sq_nonneg (partial₂ 0 R y+partial₂ 1 Z y),
        sq_nonneg (partial₂ 1 R y-partial₂ 0 Z y)]
    · nlinarith only [trace,spin,phase,sq_nonneg (partial₂ 0 R y-partial₂ 1 Z y),
        sq_nonneg (partial₂ 1 R y+partial₂ 0 Z y)]
  have product : |κ| *R y*|D|=y 0 := by
    change κ*R y*D=y 0 at area
    simpa only [abs_mul,abs_of_pos pos,abs_of_pos hy] using congrArg abs area
  have dk : 0 < |κ| *R y := mul_pos (abs_pos.mpr hk) pos
  have lower := mul_le_mul_of_nonneg_left det dk.le
  have ht : 0<τ := by
    by_contra! neg
    have n := mul_nonpos_of_nonneg_of_nonpos dk.le (show τ/2≤0 by linarith)
    linarith only [lower,product,hy,n]
  refine ⟨ht,?_,(div_le_iff₀ hy).mpr ?_⟩
  · apply (le_div_iff₀ hy).mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos (abs_pos.mpr hk) ht)]
    linarith only [lower,product]
  · simpa only [abs_of_pos pos] using angular_radius_bound hk hy trace

/-- A positive lower radius ratio gives a uniform C/r gradient estimate
directly from the first invariant, without assuming R is a multiple of r. -/
theorem phase_bound_of_radius_ratio {R Z ψ : P → ℝ} {κ u τ L : ℝ} (hu : u≠0) (hL : 0<L)
    (lower : ∀ y : P,0<y 0 → L≤R y/y 0)
    (trace : ∀ y : P,0<y 0 → traceReading R Z ψ κ u y=τ) :
    halfPlaneGradientBound ψ (Real.sqrt τ/(L*|u|)) := by
  intro y hy
  have hm := (le_div_iff₀ hy).mp (lower y hy)
  have data := bounds_of_trace_reading (trace y hy)
  have bound := data.2.2
  let S := (partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2
  have s : 0≤S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have mult := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hL.le hy.le) hm 2) (sq_nonneg u)) s
  have sq : (L*|u| *y 0)^2*S ≤ τ := by
    rw [mul_pow,mul_pow,sq_abs]
    change (R y*u)^2*S≤τ at bound
    rw [mul_pow] at bound
    rw [mul_pow] at mult
    linarith only [mult,bound]
  rw [Fin.sum_univ_two,div_div,div_pow,Real.sq_sqrt data.1]
  apply (le_div_iff₀ (sq_pos_of_pos (mul_pos (mul_pos hL (abs_pos.mpr hu)) hy))).mpr
  change S * (L*|u| *y 0)^2 ≤ τ
  rwa [mul_comm]

/-- Explicit uniform ellipticity of the forward scalar mobility and the
global gradient estimate on the entire developed positive half-plane. -/
theorem global_mobility_of_area_trace {R Z ψ : P → ℝ} {κ u τ T : ℝ}
    (hk : κ≠0) (hu : u≠0) (ht : 0<T) (pos : ∀ y : P,0<y 0 → 0<R y)
    (readings : ∀ y : P,0<y 0 → areaReading R Z κ y=y 0 ∧ traceReading R Z ψ κ u y=τ) :
    let L := 2/(|κ| *τ)
    let U := Real.sqrt τ/|κ|
    0<T*L^2 ∧ 0≤Real.sqrt τ/(L*|u|) ∧
      (∀ y : P,0<y 0 → T*L^2≤T*(R y)^2/(y 0)^2 ∧ T*(R y)^2/(y 0)^2≤T*U^2) ∧
      halfPlaneGradientBound ψ (Real.sqrt τ/(L*|u|)) := by
  let L := 2/(|κ| *τ)
  have bounds (y : P) (hy : 0<y 0) := radius_ratio_of_area_trace hy (pos y hy) hk (readings y hy).1 (readings y hy).2
  have tau := (bounds ![1,0] (by norm_num)).1
  have hl : 0<L := div_pos (by norm_num) (mul_pos (abs_pos.mpr hk) tau)
  refine ⟨mul_pos ht (sq_pos_of_pos hl),div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hl.le (abs_nonneg _)),?_,
    phase_bound_of_radius_ratio hu hl (fun y hy => (bounds y hy).2.1) (fun y hy => (readings y hy).2)⟩
  intro y hy
  rw [mul_div_assoc,←div_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (bounds y hy).2.1 2) ht.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (pos y hy).le hy.le) (bounds y hy).2.2 2) ht.le⟩

/-- The original based frame supplies uniform forward mobility, phase growth,
and the globally calibrated source before any case split on the speed or slope. -/
theorem based_rotation_forward_data {d : Vec 3} (s : BasedFrame d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0)
    (pos : 0<R (radiusHeight q)) (rr : AnalyticOnNhd ℝ R {y | 0<y 0})
    (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    : (∀ y : P,0<y 0 → 0<R y) ∧ ∃ lo H C : ℝ, 0<lo ∧ 0≤C ∧
      (∀ y : P,0<y 0 → lo≤v^2*(R y)^2/(y 0)^2 ∧ v^2*(R y)^2/(y 0)^2≤H) ∧
      halfPlaneGradientBound ψ C ∧ ∀ y : P,0<y 0 →
        weightedFluxDivergence (scalarQuotientMobility (fun z => v^2*(R z)^2/(z 0)^2)) ψ y =
          forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords*y 0 := by
  have hk := div_ne_zero hv hw
  have fixed : ∀ᶠ y in 𝓝 s.point,(spatialB s.chart y).trace=(diagonal d).trace := by
    filter_upwards [s.frame] with y f
    rw [f.2.2.1]; exact OrbitPair.trace_orthogonal _ _ f.2.1
  have read := global_readings_of_chart_germ hr mark s.inc.1 rr rz rp agree fixed
  have positive := radius_positive_of_mark (x:=radiusHeight q) hr pos rr.continuousOn (fun y hy => (read y hy).1)
  obtain ⟨hlo,hC,range,grad⟩ := global_mobility_of_area_trace hk hv (sq_pos_of_ne_zero hv) positive read
  have source := forward_source_from_incompressible s.inc hr mark hk hv rr rz rp agree (v^2)
  have scale : v^2/(v/w*v)=w := by field_simp [hv,hw]; ring
  rw [scale,←rotation_pressure_rate] at source
  exact ⟨positive,_,_,_,hlo,hC,range,grad,forward_source_of_germ (x:=radiusHeight q) hr rr rp source⟩

/-- At nonzero physical forward slope the speed-dependence/axial-phase
equivalence holds for the actual developed incompressible frame, with all
mobility, growth, area and pressure inputs derived from the chart. -/
theorem physical_speed_patch_iff_phase_patch {d : Vec 3} (s : BasedFrame d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0)
    (pos : 0<R (radiusHeight q)) (rr : AnalyticOnNhd ℝ R {y | 0<y 0})
    (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (slope : forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords≠0)
    {x p : P} (hx : 0<x 0) (hp : 0<p 0) :
    (∀ᶠ y in 𝓝 x,orbitSpeedJacobian (w^2) (v^2) R y=0) ↔ (∀ᶠ y in 𝓝 p,partial₂ 1 ψ y=0) := by
  obtain ⟨positive,_,_,_,hlo,hC,range,grad,source⟩ := based_rotation_forward_data s hr mark hw hv pos rr rz rp agree
  exact speed_patch_iff_phase_patch (pow_ne_zero 2 hw) (sq_pos_of_ne_zero hv) positive rr rp hlo hC slope
    range grad source hx hp

/-- Vanishing physical forward pressure slope forces the developed phase to
be constant everywhere on the positive half-plane. -/
theorem constant_phase_of_zero_forward_slope {d : Vec 3} (s : BasedFrame d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0)
    (pos : 0<R (radiusHeight q)) (rr : AnalyticOnNhd ℝ R {y | 0<y 0})
    (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (slope : forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords=0) :
    ∃ a : ℝ,EqOn ψ (fun _ => a) {y | 0<y 0} := by
  obtain ⟨_,lo,H,C,hlo,hC,range,grad,source⟩ := based_rotation_forward_data s hr mark hw hv pos rr rz rp agree
  let a := fun y : P => v^2*(R y)^2/(y 0)^2
  let A := scalarQuotientMobility a
  have ha : ContDiffOn ℝ 1 a {y | 0<y 0} := by
    intro y hy
    exact ((contDiffAt_const.mul (((rr y hy).contDiffAt (n:=1)).pow 2)).div
      (((ContinuousLinearMap.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt).pow 2)
      (pow_ne_zero 2 (ne_of_gt hy))).contDiffWithinAt
  have sym (y : P) (hy : 0<y 0) (i j : Fin 2) : A y i j=A y j i ∧ |A y i j|≤H := by
    have hH := hlo.le.trans ((range ![1,0] one_pos).1.trans (range ![1,0] one_pos).2)
    have hpos : 0≤a y := hlo.le.trans (range y hy).1
    have upper : a y≤H := (range y hy).2
    by_cases e : i=j <;> simp [A,scalarQuotientMobility,e,Ne.symm,eq_comm,abs_of_nonneg hpos,upper,hH]
  have eq : RegularWeightedEquation A ψ H C := by
    refine ⟨hlo.le.trans ((range ![1,0] one_pos).1.trans (range ![1,0] one_pos).2),hC,?_,
      fun y hy => (rp y hy).contDiffAt.contDiffWithinAt,fun y hy i j => (sym y hy i j).2,grad,?_⟩
    · intro i j; by_cases e : i=j <;> simp [A,scalarQuotientMobility,e,ha,contDiffOn_const]
    · intro y hy; simpa only [slope,zero_mul] using source y hy
  apply weighted_half_plane_liouville eq hlo (fun y hy i j => (sym y hy i j).1)
  intro y hy t
  have lower : lo≤a y := (range y hy).1
  have b := mul_le_mul_of_nonneg_right lower (add_nonneg (sq_nonneg (t 0)) (sq_nonneg (t 1)))
  simp [A,scalarQuotientMobility,Fin.sum_univ_two]
  linarith only [b]

/-- At nonzero forward slope, one nonzero physical twist excludes a patch
of purely radial phase anywhere on the developed quotient. -/
theorem axial_phase_nonzero_in_every_patch {d : Vec 3} (s : BasedFrame d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords) (hw : w≠0) (hv : v≠0)
    (pos : 0<R (radiusHeight q)) (rr : AnalyticOnNhd ℝ R {y | 0<y 0})
    (rz : AnalyticOnNhd ℝ Z {y | 0<y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (inj : Function.Injective d) (twist : ∃ i,principalTwist s.axes i s.point≠0)
    (slope : forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords≠0)
    {p : P} (hp : 0<p 0) : ∃ᶠ y in 𝓝 p,partial₂ 1 ψ y≠0 := by
  have dep := independent_speeds_of_twist s inj hr mark hw hv pos rr rz rp agree twist hp
  have iff := physical_speed_patch_iff_phase_patch s hr mark hw hv pos rr rz rp agree slope hp hp
  exact fun flat => dep (by simpa only [not_not] using iff.mpr (by simpa only [not_not] using flat))
end
end Ericksen.Plane.Meridian
