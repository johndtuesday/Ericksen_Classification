import Ericksen.PoleDistanceLocalCompactness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- Logarithmic polar labels at length scale δ, with a translated axial origin
and an arbitrary integer winding. No periodicity of the physical branch is assumed. -/
def poleZoomLabel (δ h : ℝ) (k : ℤ) (x : V) : V :=
  ![Real.log δ+x 0,x 1+(k:ℝ)*(2*Real.pi),h+δ*x 2]

/-- The scale, axial shift and lifted deck translation act continuously on labels. -/
theorem pole_zoom_label_continuous (δ h : ℝ) (k : ℤ) : Continuous (poleZoomLabel δ h k) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [poleZoomLabel] <;> fun_prop

/-- Physical position in log-radius, longitude and height is analytic throughout
the angular cover of the complement of the axis. -/
theorem pole_log_position_analytic (x : V) : AnalyticAt ℝ tubeLogPosition x := by
  have co (j : Fin 3):= (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt x
  apply analyticAt_pi_iff.mpr;intro j;fin_cases j
  · exact ((Real.contDiff_exp.contDiffAt (n:=ω)).analyticAt.comp (co 0)).mul ((Real.contDiff_cos.contDiffAt (n:=ω)).analyticAt.comp (co 1))
  · exact ((Real.contDiff_exp.contDiffAt (n:=ω)).analyticAt.comp (co 0)).mul ((Real.contDiff_sin.contDiffAt (n:=ω)).analyticAt.comp (co 1))
  · exact co 2

/-- In actual Cartesian coordinates the zoom is an axial translation followed
by uniform dilation. Winding affects the branch label alone. -/
theorem pole_zoom_position {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (x : V) :
    tubeLogPosition (poleZoomLabel δ h k x)=![0,0,h]+δ • tubeLogPosition x := by
  ext i;fin_cases i <;> simp [tubeLogPosition,poleZoomLabel,cyl,Real.exp_add,Real.exp_log pd,
    Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi,mul_assoc]

/-- On compact axial slabs, every fixed zoom label eventually lies in a single
slightly larger interior physical tube. The radius at that label is δ exp(x₀). -/
theorem pole_zoom_in_slab (x : V) (δ s : ℕ→ℝ) (small : Tendsto δ atTop (𝓝 0))
    (l H : ℝ) (pl : 0<l) (heights : ∀ n,|s n|∈Icc l H) :
    ∀ᶠ n in atTop,δ n*Real.exp (x 0)≤min 1 (l/2) ∧ |s n+δ n*x 2|∈Icc (l/2) (H+1) := by
  have r : Tendsto (fun n=>δ n*Real.exp (x 0)) atTop (𝓝 0):=by simpa using small.mul_const (Real.exp (x 0))
  have v : Tendsto (fun n=>|δ n*x 2|) atTop (𝓝 0):=by simpa using (small.mul_const (x 2)).abs
  filter_upwards [r.eventually (Iio_mem_nhds (lt_min one_pos (half_pos pl))),
    v.eventually (Iio_mem_nhds (lt_min one_pos (half_pos pl)))] with n hr hv
  have a:=abs_add_le (s n) (δ n*x 2)
  have b:=abs_add_le (s n+δ n*x 2) (-(δ n*x 2))
  rw [add_neg_cancel_right,abs_neg] at b
  exact ⟨hr.le,by linarith [(heights n).1,(lt_min_iff.mp hv).2],by linarith [(heights n).2,(lt_min_iff.mp hv).1]⟩

end
end Ericksen.Plane.Dilation
