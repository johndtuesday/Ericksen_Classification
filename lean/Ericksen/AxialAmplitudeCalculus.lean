import Ericksen.PhysicalOutwardBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At a stationary state both the first and second axial readings of a C²
observable are continuous and vanish. Only local regularity is used. -/
def axialRead (f : E → Y) (Z : E → E) (x : E) := fderiv ℝ f x (Z x)

theorem axialRead_contDiff {f : E → Y} {Z : E → E} {o : E}
    (hf : ContDiffAt ℝ 2 f o) (hz : ContDiffAt ℝ 1 Z o) :
    ContDiffAt ℝ 1 (axialRead f Z) o := (hf.fderiv_right (m:=1) (by norm_num)).clm_apply hz

theorem axialRead_stationary (f : E → Y) {Z : E → E} {o} (hz : Z o=0) :
    axialRead f Z o=0 := by simp [axialRead,hz]

theorem axialRead_limit {f : E → Y} {Z : E → E} {o : E} (hf : ContDiffAt ℝ 1 f o)
    (hz : ContDiffAt ℝ 1 Z o) (zero : Z o=0) :
    Tendsto (axialRead f Z) (𝓝 o) (𝓝 0) := by
  have hd := ((hf.fderiv_right (m:=0) (by norm_num)).clm_apply (hz.of_le (by norm_num))).continuousAt
  simpa only [axialRead,zero,map_zero] using hd.tendsto

theorem axialRead_rescaled {f : E → Y} {Z : E → E} {x : ℝ → E} {r j : ℝ} (hr : r≠0)
    (reg : DifferentiableAt ℝ f (x j)) (dx : HasDerivAt x (r⁻¹ • Z (x j)) j) :
    HasDerivAt (fun t => r • f (x t)) (axialRead f Z (x j)) j := by
  have h := (reg.hasFDerivAt.comp_hasDerivAt j dx).const_smul r
  simpa [Function.comp_def,axialRead,smul_smul,hr] using h

theorem axialRead_squared_scale {f : E → Y} {Z : E → E} {x : ℝ → E} {r j : ℝ} (hr : r≠0)
    (reg : DifferentiableAt ℝ f (x j)) (dx : HasDerivAt x (r⁻¹ • Z (x j)) j) (c : Y) :
    HasDerivAt (fun t => r^2 • f (x t)-c) (r • axialRead f Z (x j)) j := by
  simpa only [pow_two,mul_smul] using ((axialRead_rescaled hr reg dx).const_smul r).sub_const c

/-- On a nondegenerate convex interval, even at an endpoint, the derivative
of a fixed reading must equal the limit of any tail of within-derivative values. -/
theorem axial_derivative_limit {K : Set ℝ} {j : ℝ} (unique : UniqueDiffWithinAt ℝ K j)
    {f : ℝ → Y} {v : ℝ → Y} {w : Y} (lim : Tendsto v atTop (𝓝 w))
    (der : ∀ᶠ r in atTop,HasDerivWithinAt f (v r) K j) : HasDerivWithinAt f w K j := by
  obtain ⟨s,ds⟩ := der.exists
  have eq : v =ᶠ[atTop] fun _ => v s := der.mono fun r hr => (hr.derivWithin unique).symm.trans (ds.derivWithin unique)
  have same := tendsto_nhds_unique lim (tendsto_const_nhds.congr' eq.symm)
  rwa [same]

theorem axial_zero_const {K : Set ℝ} (cv : Convex ℝ K) {f : ℝ → Y}
    (h : ∀ j∈K,HasDerivWithinAt f 0 K j) {j k} (hj : j∈K) (hk : k∈K) : f j=f k := by
  have bd := cv.norm_image_sub_le_of_norm_hasDerivWithin_le h
    (C:=0) (fun _ _ => (norm_zero : ‖(0:Y)‖=0).le) hk hj
  exact sub_eq_zero.mp (by simpa using bd)

theorem axial_constant_slope {K : Set ℝ} (cv : Convex ℝ K) {f : ℝ → Y} {v : Y}
    (h : ∀ j∈K,HasDerivWithinAt f v K j) {k : ℝ} (hk : k∈K) :
    ∀ j∈K,f j=(f k-k • v)+j • v := by
  have zero j (hj : j∈K) : HasDerivWithinAt (fun t => f t-t • v) 0 K j := by
    simpa using (h j hj).sub ((hasDerivAt_id j).smul_const v).hasDerivWithinAt
  intro j hj
  exact sub_eq_iff_eq_add.mp (axial_zero_const cv zero hj hk)
end
end Ericksen.Plane.CylinderModes
