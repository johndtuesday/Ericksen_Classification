import Ericksen.PhysicalOutwardStationarity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on a connected open time interval for a locally C¹ autonomous field. -/
theorem connected_ode_agreement {F : E → E} (reg : ContDiff ℝ 1 F) {I : Set ℝ}
    (op : IsOpen I) (conn : IsPreconnected I) {f g : ℝ → E} {s : ℝ} (base : s∈I) (eq : f s=g s)
    (df : ∀ t∈I,HasDerivAt f (F (f t)) t) (dg : ∀ t∈I,HasDerivAt g (F (g t)) t) : EqOn f g I := by
  let A : Set I := {t | f t=g t}
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp conn
  have cl : IsClosed A := isClosed_eq
    (continuousOn_iff_continuous_restrict.mp (fun t h => (df t h).continuousAt.continuousWithinAt))
    (continuousOn_iff_continuous_restrict.mp (fun t h => (dg t h).continuousAt.continuousWithinAt))
  have opened : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t h
    change f t=g t at h
    obtain ⟨K,U,near,lip⟩ := (reg.contDiffAt (x:=f t)).exists_lipschitzOnWith
    have fU := (df t t.property).continuousAt.eventually near
    have gU := (dg t t.property).continuousAt.eventually (h ▸ near)
    have nearI : ∀ᶠ v : ℝ in 𝓝 (t:ℝ),v∈I := op.mem_nhds t.property
    have localEq := ODE_solution_unique_of_eventually (v:=fun _ => F) (s:=fun _ => U)
      (Eventually.of_forall fun _ => lip) ((nearI.mono df).and fU)
      ((nearI.mono dg).and gU) h
    exact continuous_subtype_val.continuousAt.eventually localEq
  have full := (show IsClopen A from ⟨cl,opened⟩).eq_univ ⟨⟨s,base⟩,eq⟩
  intro t ht; exact (show (⟨t,ht⟩ : I)∈A from full.symm ▸ mem_univ _)

/-- Over any fixed bounded interval of labels the common axial clock is
O(1/r). The central limit and the axial equation alone bound the derivative
on the unit interval by C/r, even when the global field is unbounded. -/
theorem exterior_unit_axial_bound [FiniteDimensional ℝ E] {F : E → E} (reg : ContDiff ℝ ∞ F)
    {z : ℝ → ℝ → E} {j : ℝ} {o : E} (ray : Tendsto (z j) atTop (𝓝 o))
    (ax : ∀ᶠ r in atTop,∀ i,HasDerivAt (fun y => z y r) (r⁻¹ • F (z i r)) i) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ r in atTop,∀ i∈Ioo (j-1) (j+1),DifferentiableAt ℝ (fun y => z y r) i ∧
      ‖deriv (fun y => z y r) i‖≤M*r⁻¹ := by
  obtain ⟨W⟩ := exists_compact_field_cutoff {o} F isCompact_singleton reg
  have near := W.agrees o (mem_singleton o)
  have at0 : cutoffFlow W (0,o)=o := cutoff_flow_zero W o
  have pull := ((cutoff_flow_continuous W).tendsto' _ _ at0).eventually near
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp pull
  have small : ∀ᶠ r : ℝ in atTop,r⁻¹<ε := tendsto_inv_atTop_zero.eventually (gt_mem_nhds ep)
  refine ⟨W.speed,W.speed.coe_nonneg,?_⟩
  filter_upwards [ax,small,ray.eventually (ball_mem_nhds o ep),eventually_gt_atTop (0:ℝ)] with r law sm close pr
  let I := Ioo (j-1) (j+1)
  let clk := fun t : ℝ => (t-j)*r⁻¹
  let f := fun t : ℝ => cutoffFlow W (clk t,z j r)
  have same (t) (ht : t∈I) : W.field (f t)=F (f t) := by
    apply inside
    change max (dist (clk t) 0) (dist (z j r) o)<ε
    apply max_lt _ close
    have time : |t-j|<1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change dist ((t-j)*r⁻¹) 0<ε
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr pr)]
    exact ((mul_lt_mul_of_pos_right time (inv_pos.mpr pr)).trans_le (by simpa using sm.le))
  have both : EqOn (fun i => z i r) f I := by
    apply connected_ode_agreement (F:=fun x => r⁻¹ • F x) (contDiff_const.smul (reg.of_le (by simp)))
      isOpen_Ioo isPreconnected_Ioo (s:=j) (show j∈I from ⟨by linarith,by linarith⟩) (by simp [f,clk,cutoff_flow_zero]) (fun i _ => law i)
    intro t ht
    have dt : HasDerivAt clk r⁻¹ t := by simpa [clk] using (((hasDerivAt_id t).sub_const j).mul_const r⁻¹)
    simpa only [Function.comp_def,←same t ht] using (cutoff_flow_time_derivative W (clk t) (z j r)).scomp t dt
  intro t ht
  refine ⟨(law t).differentiableAt,?_⟩
  rw [(law t).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),show z t r=f t from both ht,←same t ht,mul_comm]
  exact mul_le_mul_of_nonneg_right (W.bound _) (inv_nonneg.mpr pr.le)

end
end Ericksen.Plane.CylinderModes
