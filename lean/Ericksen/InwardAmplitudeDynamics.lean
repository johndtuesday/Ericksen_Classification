import Ericksen.InwardTaylorReading

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Asymptotics
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One bilinear map simultaneously supplies all normalized directional
limits of an analytic field whose constant and linear terms vanish. -/
theorem inward_quadratic_limits {Z : D → D} (an : AnalyticAt ℝ Z 0) (fixed : Z 0=0)
    (lin : fderiv ℝ Z 0=0) :
    ∃ Q : D →L[ℝ] D →L[ℝ] D,∀ v : D,
      Tendsto (fun r : ℝ => (r^2)⁻¹ • Z (r • v)) (𝓝[>] 0) (𝓝 (Q v v)) := by
  obtain ⟨Q,order⟩ := analytic_quadratic_expansion an fixed
  obtain ⟨C,_,bd⟩ := IsBigO.exists_pos order
  refine ⟨Q,?_⟩
  intro v
  have ray : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).smul_const v).mono_left nhdsWithin_le_nhds
  have limit : Tendsto (fun r : ℝ => r*(C*‖v‖^3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const (C*‖v‖^3)).mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ limit
  filter_upwards [ray.eventually bd.bound,self_mem_nhdsWithin] with r hr pr
  have pos : 0<r := pr
  have quad : Q (r • v) (r • v)=r^2 • Q v v := by simp [smul_smul,pow_two]
  have rem : ‖Z (r • v)-r^2 • Q v v‖≤C*(r*‖v‖)^3 := by
    simpa only [lin,ContinuousLinearMap.zero_apply,zero_add,quad,norm_smul,Real.norm_eq_abs,
      abs_pow,abs_norm,abs_of_pos pos,abs_mul] using hr
  rw [dist_eq_norm,show (r^2)⁻¹ • Z (r • v)-Q v v=(r^2)⁻¹ • (Z (r • v)-r^2 • Q v v) by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ pos.ne'),one_smul]]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ (r^2)⁻¹*(C*(r*‖v‖)^3) := mul_le_mul_of_nonneg_left rem (by positivity)
    _ = _ := by field_simp; ring

/-- The unstable-coordinate axial law forces the amplitudes to solve the same
homogeneous quadratic ODE at every label of the supplied interval. -/
theorem inward_amplitude_ode {Z : D → D} (an : AnalyticAt ℝ Z 0) (fixed : Z 0=0) (lin : fderiv ℝ Z 0=0) :
    ∃ Q : D →L[ℝ] D →L[ℝ] D,∀ (v : ℝ → D) (I : Set ℝ),
      (∀ j∈I,∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt v ((r^2)⁻¹ • Z (r • v j)) j) →
      ∀ j∈I,HasDerivAt v (Q (v j) (v j)) j := by
  obtain ⟨Q,lim⟩ := inward_quadratic_limits an fixed lin
  refine ⟨Q,?_⟩
  intro v I law j hj
  have eq := (law j hj).mono fun r h => h.deriv
  have id := tendsto_nhds_unique (tendsto_const_nhds.congr' eq) (lim (v j))
  exact id ▸ (law j hj).exists.choose_spec.differentiableAt.hasDerivAt

omit [CompleteSpace E] in
/-- Pull the measured axial equation back through an analytic unstable chart and
its left inverse. Only its axial linearization along the chart tangent must vanish. -/
theorem inward_chart_amplitudes [CompleteSpace D] {H : D → E} {p : E → D} {Z : E → E} {o : E}
    (ah : AnalyticAt ℝ H 0) (mark : H 0=o) (ap : AnalyticAt ℝ p o) (az : AnalyticAt ℝ Z o)
    (fixed : Z o=0) (kill : (fderiv ℝ Z o).comp (fderiv ℝ H 0)=0)
    (back : ∀ᶠ w in 𝓝 (0:D),p (H w)=w) :
    ∃ Q : D →L[ℝ] D →L[ℝ] D,∀ (z : ℝ → ℝ → E) (v : ℝ → D) (I : Set ℝ),
      (∀ j∈I,ContinuousAt v j) →
      (∀ j∈I,∀ᶠ r in 𝓝[>] (0:ℝ),∀ᶠ i in 𝓝 j,z i r=H (r • v i)) →
      (∀ j∈I,∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt (fun i => z i r) (r⁻¹ • Z (z j r)) j) →
      ∀ j∈I,HasDerivAt v (Q (v j) (v j)) j := by
  let F := fun w => fderiv ℝ p (H w) (Z (H w))
  have a := ap.fderiv.comp_of_eq ah mark
  have b := az.comp_of_eq ah mark
  have analytic : AnalyticAt ℝ F 0 := ((ContinuousLinearMap.id ℝ (E →L[ℝ] D)).analyticAt_bilinear _).comp
    (f:=fun w => (fderiv ℝ p (H w),Z (H w))) (a.prod b)
  have zjet : HasFDerivAt Z (fderiv ℝ Z o) (H 0) := mark.symm ▸ az.differentiableAt.hasFDerivAt
  have lz : HasFDerivAt (Z ∘ H) (0 : D →L[ℝ] E) 0 := by simpa only [kill] using zjet.comp 0 ah.differentiableAt.hasFDerivAt
  have zero : F 0=0 := by simp [F,mark,fixed]
  have lin : fderiv ℝ F 0=0 := by
    have dF := a.differentiableAt.hasFDerivAt.clm_apply lz
    simpa only [Function.comp_apply,mark,fixed,map_zero,ContinuousLinearMap.comp_zero,add_zero] using dF.fderiv
  obtain ⟨Q,law⟩ := inward_amplitude_ode analytic zero lin
  refine ⟨Q,?_⟩
  intro z v I cont rep axial
  apply law
  intro j hj
  have ray : Tendsto (fun r : ℝ => r • v j) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).smul_const (v j)).mono_left nhdsWithin_le_nhds
  have along := (mark ▸ ah.continuousAt.tendsto).comp ray
  filter_upwards [rep j hj,axial j hj,ray.eventually back.eventually_nhds,along.eventually ap.eventually_analyticAt,self_mem_nhdsWithin] with r e dz inverse ph pos
  have base := e.self_of_nhds
  have near : (fun i => r⁻¹ • p (z i r)) =ᶠ[𝓝 j] v := by
    filter_upwards [e,((cont j hj).const_smul r).tendsto.eventually inverse] with i hi bi
    rw [hi,bi,smul_smul,inv_mul_cancel₀ (show 0<r from pos).ne',one_smul]
  have dp := ph.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq j dz base.symm
  have d := (dp.const_smul r⁻¹).congr_of_eventuallyEq near.symm
  simpa only [F,map_smul,smul_smul,pow_two,mul_inv_rev,base] using d

end
end Ericksen.Plane.CylinderModes
