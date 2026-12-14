import Ericksen.RotationSectionMeasure
import Ericksen.RotationWalkTransfer
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Local Ericksen.Frame
open scoped ENNReal
noncomputable section

/-- Both endpoints of every rotation walk belong to the open half-plane. -/
theorem rotation_walk_endpoints {b L : ℝ} {x y : ℝ × ℝ} (walk : RotationWalk b x y L) : 0<x.1 ∧ 0<y.1 := by
  induction walk with
  | arc f reg inside => exact ⟨inside 0 ⟨le_rfl,zero_le_one⟩,inside 1 ⟨zero_le_one,le_rfl⟩⟩
  | reverse _ ih => exact ih.symm
  | append _ _ ih ik => exact ⟨ih.1,ik.2⟩

/-- Exact path lifting, endpoint displacement, and area transfer force
the physical rotation ball to have at most quadratic area. This implication
is used before comparing it with the independent exponential lower bound. -/
theorem rotation_ball_pullback_bound (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V)
    (an : ∀ p,AnalyticAt ℝ P p) (pos : ∀ p,0<(P p).1) {b δ : ℝ} (spin : b≠0) (hd : 0<δ)
    (ct : Continuous s) (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1)
    (met : ∀ p h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram (s p) h k) (R : ℝ) :
    rotationPlaneArea b (rotationReachBall b R)≤(ENNReal.ofReal (2*R/δ))^2 := by
  have diag p h : sectionEnergy (fderiv ℝ P p h)/(b^2*(P p).1^2)=killingSectionGram (s p) h h:=by
    simpa only [sectionEnergy,pow_two] using met p h h
  have low:=radius_height_lower_of_metric P s spin hd pos share sum diag
  obtain ⟨Q,left,inv⟩:=radius_height_analytic_inverse P an pos (mul_pos (sq_pos_of_ne_zero spin) (sq_pos_of_pos hd)) low
  let o:=Q (1,0)
  let E:=Metric.ball o (R/δ)
  have sub : rotationReachBall b R⊆P '' E:=by
    rintro y ⟨L,w,lt⟩
    have lift:=rotation_walk_lift s (fun p=>(an p).differentiableAt) pos diag left inv w
    have bound:=killing_walk_lower ct hd.le (fun p v=>(killing_speed_comparison s hd share sum p v).1) lift
    refine ⟨Q y,?_,(inv y (rotation_walk_endpoints w).2).1⟩
    rw [Metric.mem_ball,dist_comm,lt_div_iff₀ hd,mul_comm]
    exact bound.trans_lt lt
  have inj : Function.Injective P:=Function.LeftInverse.injective left
  have transfer:=rotation_area_image P s spin Metric.isOpen_ball.measurableSet (inj.injOn (s:=E))
    (fun p _=>(an p).differentiableAt) (fun p _=>pos p) (fun p _=>sum p) (fun p _=>met p)
  apply (measure_mono (μ:=rotationPlaneArea b) sub).trans
  rw [transfer]
  apply ((killing_area_comparison s hd share sum).2 E).trans
  dsimp only [E];rw [←ball_prod_same o.1 o.2,Measure.volume_eq_prod,Measure.prod_prod]
  simp [Real.ball_eq_Ioo,Real.volume_Ioo,pow_two,show o.1+R/δ-(o.1-R/δ)=2*R/δ by ring,
    show o.2+R/δ-(o.2-R/δ)=2*R/δ by ring]

/-- The global normalized rotation section is impossible by the two ball-area
growth estimates. No global inverse or measure transport is assumed. -/
theorem rotation_ball_growth_contradiction (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V)
    (an : ∀ p,AnalyticAt ℝ P p) (pos : ∀ p,0<(P p).1) {b δ : ℝ} (spin : b≠0) (hd : 0<δ)
    (ct : Continuous s) (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1)
    (met : ∀ p h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram (s p) h k) : False := by
  obtain ⟨R,hr,grow⟩:=rotation_area_not_quadratic spin ((2/δ)^2) (sq_pos_of_pos (by positivity))
  have bound:=rotation_ball_pullback_bound P s an pos spin hd ct share sum met R
  have eq : (ENNReal.ofReal (2*R/δ))^2=ENNReal.ofReal ((2/δ)^2*R^2):=by
    rw [←ENNReal.ofReal_pow (by positivity)];congr 1;ring
  rw [eq] at bound;exact (not_lt_of_ge bound) grow

/-- Each share is continuous directly from the measured Cartesian metric,
even when no regularity hypothesis was placed on the supplied speed array. -/
theorem measured_killing_shares_continuous (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) (reg : ContDiff ℝ 1 G)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v) : Continuous (killingShares S w) := by
  have ct (i : Fin 3) : Continuous (fun p=>sectionEnergyWeights S w p i):=by
    let v:=principalCoverAxis i
    have dc : Continuous (fun p=>fderiv ℝ G (coverPlaneSlice p) v):=
      ((reg.continuous_fderiv le_rfl).comp coverPlaneSlice.continuous).clm_apply continuous_const
    have ce : Continuous (fun p=>dot (fderiv ℝ G (coverPlaneSlice p) v) (fderiv ℝ G (coverPlaneSlice p) v)):=by
      unfold dot;exact continuous_finset_sum _ (fun j _=>((continuous_apply j).comp dc).mul ((continuous_apply j).comp dc))
    refine ce.congr (fun p=>?_)
    change Tilt.derivativeMetric G (coverPlaneSlice p) v v=_
    rw [met];simp [v,principalCoverMetric,principal_cover_duality,principalCoverSpeed,sectionEnergyWeights,coverPlaneSlice]
  exact continuous_pi fun i=>(ct i).div (continuous_finset_sum _ fun j _=>ct j)
    (fun p=>(Finset.sum_pos (fun j _=>mul_pos (weights j) (sq_pos_of_pos (positive p j))) Finset.univ_nonempty).ne')
end
end Ericksen.OneTwist
