import Ericksen.UnstableChartSeries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In every degree the composition coefficient is the Euler derivative of the chart.
The only positive resonance is degree one, prescribed in the +1 eigenspace. -/
theorem unstable_series_balance {R : E → E} {g : FormalMultilinearSeries ℝ E E}
    (hg : HasFPowerSeriesAt R g 0) (fix : R 0=0) {A : E →L[ℝ] E} (der : fderiv ℝ R 0=A)
    (split : radialSplit A) (J : D →L[ℝ] E) (eig : ∀ x,A (J x)=J x) (n : ℕ) (v : D) :
    let p := unstableSeries A J g
    g.comp p n (fun _ => v)=(n:ℝ) • p n (fun _ => v) := by
  intro p
  cases n with
  | zero => rw [FormalMultilinearSeries.comp_coeff_zero',hg.coeff_zero,fix,Nat.cast_zero,zero_smul]
  | succ n =>
    cases n with
    | zero =>
      rw [FormalMultilinearSeries.comp_coeff_one]
      have h : p 1 (fun _ => v)=J v := by rw [show p 1=J.fpowerSeries 0 1 from unstable_series_low A J g (by decide)]; rfl
      have one := eig v
      rw [←der,hg.fderiv_eq,continuousMultilinearCurryFin1_apply,Fin.snoc_zero] at one
      simpa only [h,Nat.zero_add,Nat.cast_one,one_smul] using one
    | succ n =>
      let m := n+2
      have hm : 2≤m := by dsimp [m]; omega
      let b := g.comp (chartTruncate p m) m (fun _ => v)
      have h := radial_resolvent_solves A split (k:=(m:ℝ)) (by positivity) (by positivity)
        (by have t : (2:ℝ)≤m := by exact_mod_cast hm
            linarith) b
      change g.comp p m (fun _ => v)=(m:ℝ) • p m (fun _ => v)
      rw [unstable_comp_top hg p (by omega : 0<m),der]
      have coeff : p m (fun _ => v)=radialResolvent A m b := by
        rw [show p m=_ from unstable_series_high A J g hm]; rfl
      rw [coeff]
      exact (add_comm _ b).trans (sub_eq_iff_eq_add.mp h).symm

variable [CompleteSpace E]

/-- Summing a convergent Euler coefficient identity gives the exact invariant field
identity on an open neighborhood in the whole parameter space. -/
theorem unstable_euler_sum {H : D → E} {p : FormalMultilinearSeries ℝ D E}
    (hp : HasFPowerSeriesAt H p 0) {R : E → E} {g : FormalMultilinearSeries ℝ E E}
    (hg : HasFPowerSeriesAt R g (H 0))
    (bal : ∀ n (v : D),g.comp p n (fun _ => v)=(n:ℝ) • p n (fun _ => v)) :
    ∀ᶠ v in 𝓝 0,fderiv ℝ H v v=R (H v) := by
  obtain ⟨ρ,exp⟩ := hp
  filter_upwards [exp.fderiv.hasFPowerSeriesAt.eventually_hasSum_sub,(hg.comp exp.hasFPowerSeriesAt).eventually_hasSum_sub] with v hd hr
  simp only [sub_zero,Function.comp_apply,bal] at hd hr
  have h := (ContinuousLinearMap.apply ℝ E v).hasSum hd
  have shifted := (hasSum_nat_add_iff' 1).mpr hr
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_smul,sub_zero] at shifted
  apply HasSum.unique _ shifted
  simpa only [ContinuousLinearMap.apply_apply,FormalMultilinearSeries.derivSeries_apply_diag,Nat.cast_smul_eq_nsmul] using h

/-- Every analytic radial field with the three allowed weights has a convergent
unstable parametrization tangent to inclusion, with exact radial velocity u ↦ u. -/
theorem unstable_analytic_chart {R : E → E} (ana : AnalyticAt ℝ R 0) (fix : R 0=0)
    {A : E →L[ℝ] E} (der : fderiv ℝ R 0=A) (split : radialSplit A) :
    ∃ H : growingSpace A → E,AnalyticAt ℝ H 0 ∧ H 0=0 ∧
      fderiv ℝ H 0=(growingSpace A).subtypeL ∧ ∀ᶠ v in 𝓝 0,fderiv ℝ H v v=R (H v) := by
  obtain ⟨g,hg⟩ := ana
  let J := (growingSpace A).subtypeL
  let p : FormalMultilinearSeries ℝ (growingSpace A) E := unstableSeries A J g
  have hp := (p.hasFPowerSeriesOnBall (unstable_series_radius A J g hg.radius_pos)).hasFPowerSeriesAt
  have mark : p.sum 0=0 := by
    rw [←hp.coeff_zero (fun _ => 0),show p 0=J.fpowerSeries 0 0 from unstable_series_low A J g (by decide)]
    simp
  refine ⟨p.sum,hp.analyticAt,mark,?_,unstable_euler_sum hp (mark ▸ hg) ?_⟩
  · rw [hp.fderiv_eq,show p 1=J.fpowerSeries 0 1 from unstable_series_low A J g (by decide)]
    simp [J]
  · exact unstable_series_balance hg fix der split J (fun v => sub_eq_zero.mp v.property)

end
end Ericksen.Plane.CylinderModes
