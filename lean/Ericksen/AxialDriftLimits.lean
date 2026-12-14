import Ericksen.AxialDriftScale

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- At the displaced label the normalized axial velocity gains a factor 1/r.
The input equality is local in the scaled label at the evaluation point. -/
theorem drift_axial_velocity {H : D → E} {Z : E → E} {x : ℝ → E} (k r t : ℝ) (hr : r≠0) (u v : D)
    (dx : HasDerivAt x (r⁻¹ • Z (x (k+r^2*t))) (k+r^2*t)) (reg : DifferentiableAt ℝ H (u+t • v))
    (eq : (fun s => x (k+r^2*s)) =ᶠ[𝓝 t] (fun s => H (u+s • v))) :
    Z (x (k+r^2*t))=r⁻¹ • fderiv ℝ H (u+t • v) v := by
  have clk : HasDerivAt (fun s : ℝ => k+r^2*s) (r^2) t := by
    simpa using (((hasDerivAt_id t).const_mul (r^2)).const_add k)
  have ds : HasDerivAt (fun s : ℝ => u+s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add u)
  have lhs := dx.scomp t clk
  have rhs := reg.hasFDerivAt.comp_hasDerivAt t ds
  have same := (lhs.congr_of_eventuallyEq eq.symm).unique rhs
  have scaled := congrArg (fun y : E => r⁻¹ • y) same
  simpa [smul_smul,pow_two,hr,mul_assoc] using scaled

/-- A scaled label segment with analytic chart agreement has a limit along the given state family at
each scaled label, and each such limit is stationary for the axial field. -/
theorem drift_stationary_limits {H : D → E} {Z : E → E} {z : ℝ → ℝ → E} {u : ℝ → D}
    (lim : Tendsto u atTop (𝓝 0)) (v : D) (k : ℝ) {δ : ℝ}
    (az : ∀ x, ContinuousAt Z x)
    (field : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • Z (z j r)) j)
    (reg : ∀ t∈Ioo (-δ) δ, AnalyticAt ℝ H (t • v))
    (tail : ∀ᶠ r in atTop,∀ t∈Ioo (-δ) δ,z (k+r^2*t) r=H (u r+t • v) ∧ AnalyticAt ℝ H (u r+t • v)) :
    ∀ t∈Ioo (-δ) δ,Tendsto (fun r => z (k+r^2*t) r) atTop (𝓝 (H (t • v))) ∧ Z (H (t • v))=0 := by
  intro t ht
  have param : Tendsto (fun r => u r+t • v) atTop (𝓝 (t • v)) := by simpa using lim.add_const (t • v)
  have sol : Tendsto (fun r => z (k+r^2*t) r) atTop (𝓝 (H (t • v))) :=
    ((reg t ht).continuousAt.tendsto.comp param).congr' (tail.mono fun r h => (h t ht).1.symm)
  have jac : ContinuousAt (fun x => fderiv ℝ H x v) (t • v) :=
    (((reg t ht).contDiffAt (n:=1)).fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const |>.continuousAt
  have rate : (fun r => Z (z (k+r^2*t) r)) =ᶠ[atTop] (fun r => r⁻¹ • fderiv ℝ H (u r+t • v) v) := by
    filter_upwards [tail,field,eventually_gt_atTop (0:ℝ)] with r h dz pos
    have eq : (fun s => z (k+r^2*s) r) =ᶠ[𝓝 t] (fun s => H (u r+s • v)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (h s hs).1
    exact drift_axial_velocity k r t pos.ne' _ _ (dz _) (h t ht).2.differentiableAt eq
  have vanish : Tendsto (fun r => r⁻¹ • fderiv ℝ H (u r+t • v) v) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.smul (jac.tendsto.comp param)
  exact ⟨sol,tendsto_nhds_unique ((az _).tendsto.comp sol) (vanish.congr' rate.symm)⟩
end
end Ericksen.Plane.CylinderModes
