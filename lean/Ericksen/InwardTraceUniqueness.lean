import Ericksen.InwardCentralAmplitude

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Asymptotics
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- The first differing Taylor coefficient of two inward radial solutions
is an eigenvector at its own radial weight. Both ODEs are used only for positive radii. -/
theorem inward_leading_difference {R : D → D} {A : D →L[ℝ] D} (lin : HasStrictFDerivAt R A 0)
    {f g b : ℝ → D} (m : ℕ) (af : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0) (ab : AnalyticAt ℝ b 0)
    (mf : f 0=0) (mg : g 0=0) (factor : ∀ᶠ r in 𝓝 (0:ℝ),f r-g r=r^(m+1) • b r)
    (df : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt f (r⁻¹ • R (f r)) r)
    (dg : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt g (r⁻¹ • R (g r)) r) :
    A (b 0)=((m+1:ℕ):ℝ) • b 0 := by
  let v := fun r : ℝ => ((m+1:ℕ):ℝ) • b r+r • deriv b r-A (b r)
  have cont : ContinuousAt v 0 := ((ab.continuousAt.const_smul _).add (continuousAt_id.smul ab.deriv.continuousAt)).sub
    (A.continuous.continuousAt.comp ab.continuousAt)
  have limit := (mf ▸ af.continuousAt.tendsto).prodMk_nhds (mg ▸ ag.continuousAt.tendsto)
  have small (ε : ℝ) (ep : 0<ε) : ‖v 0‖≤ε*‖b 0‖ := by
    apply le_of_tendsto_of_tendsto (cont.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      ((ab.continuousAt.norm.tendsto.const_mul ε).mono_left nhdsWithin_le_nhds)
    filter_upwards [(limit.eventually (lin.isLittleO.bound ep)).filter_mono nhdsWithin_le_nhds,
      factor.eventually_nhds.filter_mono nhdsWithin_le_nhds,ab.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      df,dg,self_mem_nhdsWithin] with r bound eq analytic hf hg pr
    have pos : 0<r := pr
    have der := (((hasDerivAt_pow (m+1) r).smul analytic.differentiableAt.hasDerivAt).congr_of_eventuallyEq eq)
    have slope := (hf.sub hg).unique der
    have id : R (f r)-R (g r)=r^(m+1) • (((m+1:ℕ):ℝ) • b r+r • deriv b r) := by
      calc
        _ = r • (r⁻¹ • R (f r)-r⁻¹ • R (g r)) := by simp [smul_sub,smul_smul,pos.ne']
        _ = _ := by rw [slope]; simp only [smul_add,smul_smul,Nat.add_sub_cancel,pow_succ]; module
    change ‖R (f r)-R (g r)-A (f r-g r)‖≤ε*‖f r-g r‖ at bound
    rw [id,eq.self_of_nhds,map_smul,←smul_sub,norm_smul,norm_smul] at bound
    rw [mul_left_comm] at bound
    exact (le_of_mul_le_mul_left bound (norm_pos_iff.mpr (pow_ne_zero _ pos.ne')))
  have zero := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=‖v 0‖))
    (show Tendsto (fun ε : ℝ => ε*‖b 0‖) (𝓝[>] 0) (𝓝 0) by simpa using
      ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const ‖b 0‖).mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ),‖v 0‖≤ε*‖b 0‖ by filter_upwards [self_mem_nhdsWithin] with ε h; exact small ε h)
  have e := norm_eq_zero.mp (zero.antisymm (norm_nonneg _))
  exact (show ((m+1:ℕ):ℝ) • b 0=A (b 0) by simpa only [v,zero_smul,add_zero,sub_eq_zero] using e).symm

/-- For a radial operator with the physical three weights, the first
derivative determines the entire analytic inward central trace as a germ. -/
theorem inward_trace_unique {R : D → D} {A : D →L[ℝ] D} (lin : HasStrictFDerivAt R A 0) (split : radialSplit A)
    {f g : ℝ → D} (af : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0) (mf : f 0=0) (mg : g 0=0)
    (tangent : deriv f 0=deriv g 0) (df : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt f (r⁻¹ • R (f r)) r)
    (dg : ∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt g (r⁻¹ • R (g r)) r) : f =ᶠ[𝓝 0] g := by
  by_contra neq
  obtain ⟨n,b,ab,nz,fac⟩ := (af.sub ag).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by simpa only [Pi.sub_apply,sub_eq_zero] using neq)
  have factor : ∀ᶠ r in 𝓝 (0:ℝ),f r-g r=r^n • b r := by simpa only [sub_zero] using fac
  cases n with
  | zero => exact nz (by simpa [mf,mg] using factor.self_of_nhds.symm)
  | succ m =>
    cases m with
    | zero =>
      have eq : (fun r : ℝ => f r-g r) =ᶠ[𝓝 0] (fun r => r • b r) := by simpa using factor
      have der := eq.deriv_eq
      have d : HasDerivAt (fun r : ℝ => r • b r) (b 0) 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul ab.differentiableAt.hasDerivAt
      rw [(af.differentiableAt.hasDerivAt.sub ag.differentiableAt.hasDerivAt).deriv,d.deriv,tangent,sub_self] at der
      exact nz (by simpa using der.symm)
    | succ m =>
      have h := inward_leading_difference lin (m+1) af ag ab mf mg factor df dg
      obtain ⟨_,_,unique⟩ := unstable_higher_coefficient A split (m+2) (by omega) 0
      apply nz
      exact (unique _ (sub_eq_zero.mpr h.symm)).trans (unique 0 (by simp)).symm

end
end Ericksen.Plane.CylinderModes
