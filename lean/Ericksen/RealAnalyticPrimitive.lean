import Ericksen.CartesianArcRigidity
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MeasureTheory

/-- Every real analytic scalar germ has a real analytic local primitive.
Coefficient integration preserves a positive radius of convergence. -/
theorem analytic_primitive_germ {f : ℝ → ℝ} {x : ℝ} (an : AnalyticAt ℝ f x) :
    ∃ Q : ℝ → ℝ,AnalyticAt ℝ Q x ∧ ∀ᶠ t in 𝓝 x,HasDerivAt Q (f t) t := by
  obtain ⟨p,r,hp⟩ := an
  let c : ℕ → ℝ
    | 0 => 0
    | n+1 => p.coeff n/(n+1)
  let q := FormalMultilinearSeries.ofScalars ℝ c
  obtain ⟨v,hv,vr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨C,_,bound⟩ := p.norm_mul_pow_le_of_lt_radius (vr.trans_le hp.r_le)
  have rad : 0<q.radius := hv.trans_le (q.le_radius_of_bound (C*v) (by
    intro n
    rw [q.norm_apply_eq_norm_coef,FormalMultilinearSeries.coeff_ofScalars]
    cases n with
    | zero =>
      have cpos := (norm_nonneg (p 0)).trans (by simpa using bound 0)
      simpa [c] using mul_nonneg cpos v.coe_nonneg
    | succ n =>
      have h : 1≤|(n:ℝ)+1| := by rw [abs_of_nonneg (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
      have smaller : ‖c (n+1)‖≤‖p n‖ := by
        rw [p.norm_apply_eq_norm_coef]; change ‖p.coeff n/((n:ℝ)+1)‖≤_
        rw [norm_div,Real.norm_eq_abs ((n:ℝ)+1)]
        exact div_le_self (norm_nonneg _) h
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right smaller (pow_nonneg v.coe_nonneg _)).trans (bound n)) v.coe_nonneg))
  let Q := fun t : ℝ => q.sum (t-x)
  have hQ : HasFPowerSeriesOnBall Q q x q.radius := by
    refine ⟨le_rfl,rad,fun {y} hy => ?_⟩
    simpa [Q] using q.hasSum hy
  have aq := hQ.analyticAt
  refine ⟨Q,aq,?_⟩
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp.hasFPowerSeriesAt,
    hasFPowerSeriesAt_iff'.mp hQ.fderiv.hasFPowerSeriesAt,aq.eventually_analyticAt] with t h dh dt
  have val := (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).hasSum dh
  have hd : deriv Q t=f t := by
    change _=f t
    apply HasSum.unique _ h
    convert val using 1
    ext n
    change (t-x)^n • p.coeff n=((t-x)^n • q.derivSeries.coeff n) 1
    rw [ContinuousLinearMap.smul_apply,FormalMultilinearSeries.derivSeries_coeff_one,
      FormalMultilinearSeries.coeff_ofScalars]
    simp [c,nsmul_eq_mul]; left; field_simp [show (n:ℝ)+1≠0 by positivity]
  exact hd ▸ dt.differentiableAt.hasDerivAt

/-- A differentiable scalar germ whose derivative agrees with an
analytic germ is real analytic at the base point. -/
theorem analytic_of_local_primitive {g f : ℝ → ℝ} {x : ℝ} (an : AnalyticAt ℝ f x)
    (dg : ∀ᶠ t in 𝓝 x,HasDerivAt g (f t) t) : AnalyticAt ℝ g x := by
  obtain ⟨Q,aq,dQ⟩ := analytic_primitive_germ an
  have eq := stationary_longitude_germ (f:=fun t => g t-Q t) (by
    filter_upwards [dg,dQ] with t hg hq
    have d : HasDerivAt (fun s => g s-Q s) 0 t := by simpa only [sub_self] using hg.sub hq
    apply d.hasFDerivAt.congr_fderiv; ext; simp)
  apply (analyticAt_const.add aq : AnalyticAt ℝ (fun t => (g x-Q x)+Q t) x).congr
  exact eq.mono fun _ h => (sub_eq_iff_eq_add.mp h).symm

/-- On a connected open subset of the real line, a real analytic
density has an analytic primitive taking any prescribed value at the
base point. The value at other labels is the oriented interval integral. -/
theorem analytic_interval_primitive {U : Set ℝ} (op : IsOpen U) (conn : IsPreconnected U)
    {u : ℝ} (hu : u∈U) {f : ℝ → ℝ} (an : AnalyticOnNhd ℝ f U) (y : ℝ) :
    ∃ Y : ℝ → ℝ,Y u=y ∧ AnalyticOnNhd ℝ Y U ∧ ∀ t∈U,HasDerivAt Y (f t) t := by
  let Y := fun t : ℝ => y+∫ x in u..t,f x
  have d (t : ℝ) (ht : t∈U) : HasDerivAt Y (f t) t := by
    have sub : uIcc u t ⊆ U := conn.ordConnected.uIcc_subset hu ht
    have di := intervalIntegral.integral_hasDerivAt_right (an.continuousOn.mono sub).intervalIntegrable
      (an.continuousOn.stronglyMeasurableAtFilter op t ht) (an t ht).continuousAt
    exact di.const_add y
  exact ⟨Y,by simp [Y],fun t ht => analytic_of_local_primitive (an t ht) ((show ∀ᶠ z in 𝓝 t,z∈U from op.mem_nhds ht).mono d),d⟩

end
end Ericksen.Plane
