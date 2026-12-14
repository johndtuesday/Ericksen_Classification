import Ericksen.InwardAxialWindow

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- From a single inward limit one can let the scaled axial width grow without bound.
The window and uniform error use only the observed central error and the axial ODE.
This conclusion does not assert a positive lower bound on the physical width r*T(r). -/
theorem inward_growing_clock {F : E → E} (smooth : ContDiff ℝ ∞ F) {o : E} (fixed : F o=0)
    {z : ℝ → ℝ → E} {j : ℝ} (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o))
    (ax : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ i,HasDerivAt (fun y => z y r) (r⁻¹ • F (z i r)) i) :
    ∃ T : ℝ → ℝ,Tendsto T (𝓝[>] 0) atTop ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ s∈Ioo (-(T r)) (T r),
      dist (z (j+r*s) r) o≤Real.sqrt (dist (z j r) o+r) := by
  obtain ⟨L,η,lp,ep,est⟩ := inward_clock_estimate smooth fixed
  let e := fun r => dist (z j r) o+r
  have l0 : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    simpa [e] using (tendsto_iff_dist_tendsto_zero.mp lim).add ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds)
  have positive : ∀ᶠ r in 𝓝[>] (0:ℝ),0<e r := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact add_pos_of_nonneg_of_pos dist_nonneg hr
  have invlim := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨l0,positive⟩)
  let T := fun r => (2*(L+1))⁻¹*Real.log (e r)⁻¹
  have far : Tendsto T (𝓝[>] 0) atTop := (Real.tendsto_log_atTop.comp invlim).const_mul_atTop (by positivity)
  have decay : Tendsto (fun r => Real.sqrt (e r)) (𝓝[>] 0) (𝓝 0) := by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp l0
  refine ⟨T,far,?_⟩
  filter_upwards [positive,far.eventually_gt_atTop 0,decay.eventually (gt_mem_nhds ep),ax,self_mem_nhdsWithin] with r pe pt sm law pr
  have clock : L*T r ≤ Real.log (e r)⁻¹/2 := by
    have id : (L+1)*T r=Real.log (e r)⁻¹/2 := by dsimp [T]; field_simp; ring
    linarith
  have eb : dist (z j r) o*Real.exp (L*T r)≤Real.sqrt (e r) := by
    have er : dist (z j r) o≤e r := le_add_of_nonneg_right (le_of_lt (show 0<r from pr))
    calc
      _ ≤ e r * Real.exp (Real.log (e r)⁻¹/2) := mul_le_mul er (Real.exp_le_exp.mpr clock) (Real.exp_pos _).le pe.le
      _ = Real.sqrt (e r) := by
        rw [Real.exp_half,Real.exp_log (inv_pos.mpr pe),Real.sqrt_inv,←div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr pe).ne',Real.mul_self_sqrt pe.le]
  intro s hs
  apply (est (fun i => z i r) j r _ pr pt law (eb.trans_lt sm) s hs).trans
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le lp)) dist_nonneg).trans eb

end
end Ericksen.Plane.CylinderModes
