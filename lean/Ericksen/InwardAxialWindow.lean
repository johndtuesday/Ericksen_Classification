import Ericksen.OutwardMeridianCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a stationary point the complete cutoff flow is stationary at every clock time. -/
theorem cutoff_stationary_path {F : E → E} {o : E} (fixed : F o=0) (W : CompactFieldCutoff {o} F)
    (t : ℝ) : cutoffFlow W (t,o)=o := by
  have eq := (W.agrees o (mem_singleton o)).self_of_nhds.trans fixed
  exact connected_ode_agreement (W.smooth.of_le (by simp)) isOpen_univ isPreconnected_univ (mem_univ (0:ℝ))
    (f:=fun t => cutoffFlow W (t,o)) (g:=fun _ => o) (cutoff_flow_zero W o)
    (fun s _ => cutoff_flow_time_derivative W s o) (fun s _ => by simpa only [eq] using hasDerivAt_const s o)
    (mem_univ t)

/-- The axial clock gives an explicit estimate on any growing time window whose
amplified central error stays inside the cutoff's agreement neighborhood. -/
theorem inward_clock_estimate {F : E → E} (smooth : ContDiff ℝ ∞ F) {o : E} (fixed : F o=0) :
    ∃ L η : ℝ,0≤L ∧ 0<η ∧ ∀ (f : ℝ → E) (j r T : ℝ),0<r → 0<T →
      (∀ i,HasDerivAt f (r⁻¹ • F (f i)) i) → dist (f j) o * Real.exp (L*T)<η →
      ∀ s∈Ioo (-T) T,dist (f (j+r*s)) o≤dist (f j) o*Real.exp (L*|s|) := by
  obtain ⟨W⟩ := exists_compact_field_cutoff {o} F isCompact_singleton smooth
  obtain ⟨η,ep,inside⟩ := Metric.mem_nhds_iff.mp (W.agrees o (mem_singleton o))
  refine ⟨W.rate,η,W.rate.coe_nonneg,ep,?_⟩
  intro f j r T pr pt ode small
  let g := fun s : ℝ => cutoffFlow W (s,f j)
  have bd (s : ℝ) : dist (g s) o ≤ dist (f j) o * Real.exp (W.rate * |s|) := by
    simpa only [g,cutoff_stationary_path fixed W] using cutoff_flow_spatial_estimate W s (f j) o
  have same (s) (hs : s∈Ioo (-T) T) : W.field (g s)=F (g s) := by
    apply inside
    apply lt_of_le_of_lt (bd s) (lt_of_le_of_lt _ small)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (abs_lt.mpr hs).le W.rate.coe_nonneg)) dist_nonneg
  have eq := connected_ode_agreement (smooth.of_le (by simp)) isOpen_Ioo isPreconnected_Ioo
    (f:=fun s => f (j+r*s)) (g:=g) (show (0:ℝ)∈Ioo (-T) T from ⟨by linarith,pt⟩)
    (by simp [g,cutoff_flow_zero])
    (fun s _ => by simpa only [Function.comp_def,id_eq,mul_one,smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using
      (ode (j+r*s)).scomp s (((hasDerivAt_id s).const_mul r).const_add j))
    (fun s hs => by simpa only [←same s hs] using cutoff_flow_time_derivative W s (f j))
  intro s hs
  rw [show f (j+r*s)=g s from eq hs]
  exact bd s

/-- Convergence on the central ray is uniform on every fixed bounded interval
of rescaled labels. Its physical width is proportional to the radius. -/
theorem inward_scaled_window {F : E → E} (smooth : ContDiff ℝ ∞ F) {o : E} (fixed : F o=0)
    {z : ℝ → ℝ → E} {j : ℝ} (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun y => z y r) (r⁻¹ • F (z i r)) i)
    {T ε : ℝ} (pt : 0<T) (ep : 0<ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ s∈Ioo (-T) T,dist (z (j+r*s) r) o<ε := by
  obtain ⟨L,η,lp,hη,est⟩ := inward_clock_estimate smooth fixed
  have err : Tendsto (fun r => dist (z j r) o*Real.exp (L*T)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp lim).mul_const (Real.exp (L*T)))
  filter_upwards [self_mem_nhdsWithin,ax,err.eventually (gt_mem_nhds (lt_min hη ep))] with r pr law close s hs
  apply lt_of_le_of_lt (est (fun i => z i r) j r T pr pt law (lt_of_lt_of_le close (min_le_left _ _)) s hs)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le close (min_le_right _ _))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le lp)) dist_nonneg

end
end Ericksen.Plane.CylinderModes
