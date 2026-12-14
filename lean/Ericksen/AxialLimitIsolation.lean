import Ericksen.AxialDriftLimits

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {D E X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Limits along escaping radii and arbitrary moving labels of this state family. -/
def movingAxialLimit (z : ℝ → ℝ → E) (x : E) : Prop :=
  ∃ r j : ℕ → ℝ,Tendsto r atTop atTop ∧ Tendsto (fun n => z (j n) (r n)) atTop (𝓝 x)

/-- Isolation is tested only on limits reached by the specified family. -/
def isolatedAxialLimits (z : ℝ → ℝ → E) (Z : E → E) (o : E) : Prop :=
  ∀ᶠ x in 𝓝 o,movingAxialLimit z x → Z x=0 → x=o

omit [NormedSpace ℝ E] in
theorem drift_moving_limit {z : ℝ → ℝ → E} {t k : ℝ} {x : E}
    (lim : Tendsto (fun r : ℝ => z (k+r^2*t) r) atTop (𝓝 x)) : movingAxialLimit z x :=
  ⟨fun n => n,fun n => k+(n:ℝ)^2*t,tendsto_natCast_atTop_atTop,lim.comp tendsto_natCast_atTop_atTop⟩

omit [NormedSpace ℝ E] in
theorem drift_zero_of_isolated_limits {H : D → E} {o : E} (cont : ContinuousAt H 0) (mark : H 0=o)
    {U : Set D} (nhd : U∈𝓝 0) (inj : InjOn H U) {z : ℝ → ℝ → E} {Z : E → E}
    (iso : isolatedAxialLimits z Z o) (v : D) {δ : ℝ} (pos : 0<δ)
    (limits : ∀ t∈Ioo (-δ) δ,movingAxialLimit z (H (t • v)) ∧ Z (H (t • v))=0) : v=0 := by
  have line : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).smul_const v
  have vals : (fun t : ℝ => t • v) =ᶠ[𝓝 0] (fun _ => (0:D)) := by
    have im : Tendsto (fun t : ℝ => H (t • v)) (𝓝 0) (𝓝 o) := (mark ▸ cont.tendsto).comp line
    filter_upwards [im.eventually iso,line.eventually_mem nhd,Ioo_mem_nhds (neg_neg_of_pos pos) pos] with t unique ht band
    obtain ⟨seen,fix⟩ := limits t band
    exact inj ht (mem_of_mem_nhds nhd) ((unique seen fix).trans mark.symm)
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:D)).congr_of_eventuallyEq vals)

/-- The scaled-label argument excludes a fast slope when the nearby stationary
moving-label limits are isolated. Neither realization nor isolation is presumed from capture. -/
theorem fast_slope_zero_of_isolation [CompleteSpace E] {H : X×Y → E} {o : E}
    (ana : AnalyticAt ℝ H 0) (mark : H 0=o) {U : Set (X×Y)} (nhd : U∈𝓝 0) (inj : InjOn H U)
    (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b v : Y) (k : ℝ) {z : ℝ → ℝ → E} {Z : E → E}
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (field : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • Z (z j r)) j)
    (az : ∀ x,ContinuousAt Z x) (iso : isolatedAxialLimits z Z o)
    (central : ∀ᶠ r in atTop,∀ᶠ j in 𝓝 k,z j r=H (stableExteriorRay Q a (b+j • v) r)) : v=0 := by
  let u := stableExteriorRay Q a (b+k • v)
  let w : X×Y := (0,v)
  have lim := stableExteriorRay_tendsto Q a (b+k • v)
  have germ : ∀ᶠ r in atTop,∀ᶠ t in 𝓝 0,z (k+r^2*t) r=H (u r+t • w) := by
    filter_upwards [central,eventually_gt_atTop (0:ℝ)] with r hr pos
    have clock : Tendsto (fun t : ℝ => k+r^2*t) (𝓝 0) (𝓝 k) := by
      simpa using (continuous_const.add (continuous_const.mul continuous_id)).tendsto (0:ℝ)
    filter_upwards [clock.eventually hr] with t ht
    simpa only [u,w,affine_exterior_drift Q a b v k t pos.ne'] using ht
  obtain ⟨δ,dp,small,tail⟩ := drift_analytic_continuation ana lim w k z labels germ
  have limits := drift_stationary_limits lim w k az field small tail
  have eq := drift_zero_of_isolated_limits ana.continuousAt mark nhd inj iso w dp fun t ht =>
    ⟨drift_moving_limit (limits t ht).1,(limits t ht).2⟩
  exact congrArg Prod.snd eq
end
end Ericksen.Plane.CylinderModes
