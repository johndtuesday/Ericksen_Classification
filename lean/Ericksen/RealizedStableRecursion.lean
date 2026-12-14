import Ericksen.StableCoefficientRecursion

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "EndR" => E →L[ℝ] E

theorem truncated_chart_equal {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ D F) (m : ℕ) : (chartTruncate p m).partialSum m=p.partialSum m := by
  funext v; apply Finset.sum_congr rfl; intro j hj; simp [chartTruncate,Finset.mem_range.mp hj]

theorem radialForcing_leading (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    {R : E → E} {g : FormalMultilinearSeries ℝ E E} (hg : HasFPowerSeriesAt R g 0)
    (p : FormalMultilinearSeries ℝ (stableDomain A) E) (n : ℕ) (hz : p.partialSum n 0=0)
    (h : jetOrder (normalDefect A Q R (p.partialSum n)) n) :
    jetOrder (fun v => normalDefect A Q R (p.partialSum n) v+homogeneousValue (radialForcing A Q g p n) v) (n+1) := by
  let F := p.partialSum n
  let L := stableLinearRate A
  let N := stableQuadraticRate A Q
  let t := chartTruncate p n
  have field : HasFPowerSeriesAt R g (F 0) := by simpa only [F,hz] using hg
  have comp := field.comp (chartTruncate_series p n)
  have tr := finiteTransport_series L N t n
  rw [truncated_chart_equal] at tr
  let B := normalDefect A Q R F
  let b := g.comp t-finiteTransport L N t n
  have coeff : HasFPowerSeriesAt (-B) b 0 := by
    apply (comp.sub tr).congr
    exact Eventually.of_forall fun v => by dsimp [B,normalDefect,normalVelocity,L,N,F]; abel
  have eq (v) := truncated_diagonal b n (fun j => taylor_below_order coeff h.neg_left j) v
  have tail : jetOrder (fun v => -B v-homogeneousValue (radialForcing A Q g p n) v) (n+1) := by
    simpa only [jetOrder,zero_add,Pi.neg_apply,eq,homogeneousValue,radialForcing,b,t,L,N] using coeff.isBigO_sub_partialSum_pow (n+1)
  exact tail.neg_left.congr_left (fun v => by dsimp [B,F]; abel)

/-- The bounded representative, computed from field composition and velocity transport,
improves the actual analytic invariance error of the partial sum by a full order. -/
theorem recursive_defect_step (A : EndR) (split : radialSplit A) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    {R : E → E} {g : FormalMultilinearSeries ℝ E E} (hg : HasFPowerSeriesAt R g 0) (der : fderiv ℝ R 0=A)
    (p : FormalMultilinearSeries ℝ (stableDomain A) E) {n : ℕ} (deg : 3≤n) (hz : p.partialSum n 0=0)
    (coeff : p n=stablePolynomialInverse A (radialForcing A Q g p n)) (h : jetOrder (normalDefect A Q R (p.partialSum n)) n) :
    jetOrder (normalDefect A Q R (p.partialSum (n+1))) (n+1) := by
  let F := p.partialSum n
  let U := homogeneousValue (p n)
  let L := stableLinearRate A
  let N := stableQuadraticRate A Q
  have solve (v) : fderiv ℝ U v (L v)-A (U v)=homogeneousValue (radialForcing A Q g p n) v := by
    change fderiv ℝ (homogeneousValue (p n)) v (L v)-A (homogeneousValue (p n) v)=_
    conv_lhs => rw [coeff]
    exact stable_polynomial_homological A split deg _ v
  have hf : AnalyticAt ℝ F 0 := (chartTruncate_series p n).analyticAt
  have uz : U 0=0 := (homogeneous_zero_jet (by omega : 2≤n) (p n)).1
  have cf : Tendsto F (𝓝 0) (𝓝 0) := hz ▸ hf.continuousAt.tendsto
  have cu : Tendsto U (𝓝 0) (𝓝 0) := uz ▸ (homogeneous_analytic (p n) 0).continuousAt.tendsto
  have fo : jetOrder F 1 := by simpa [jetOrder,hz,F] using hf.differentiableAt.isBigO_sub.norm_right
  have inc := analytic_increment_order hg.analyticAt fo (homogeneous_order (p n)) (by omega : 1≤n) cf cu
  have extra := homogeneous_quadratic_velocity (by omega : 1≤n) (p n) N
  have err := radialForcing_leading A Q hg p n hz h
  have suc : p.partialSum (n+1)=(fun v => F v+U v) := by funext v; simp [F,U,homogeneousValue,FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
  apply ((err.add extra).sub inc).congr' _ EventuallyEq.rfl
  filter_upwards [hf.eventually_analyticAt] with v hv
  have dF := hv.differentiableAt.hasFDerivAt.add (homogeneous_analytic (p n) v).differentiableAt.hasFDerivAt
  rw [suc]
  change (_+_)-_ = fderiv ℝ (fun v => F v+homogeneousValue (p n) v) v (normalVelocity A Q v)-_
  rw [dF.fderiv,ContinuousLinearMap.add_apply]
  simp only [Pi.add_apply,Pi.sub_apply,normalDefect,normalVelocity,map_add,der]
  dsimp only [F,U,L,N] at *
  linear_combination (norm := abel) -(solve v)

/-- The specified recursively bounded series has precisely the all-order invariance property
from Stage 7, with its fixed physically calibrated quadratic term. -/
theorem recursiveStableSeries_formal (A : EndR) (split : radialSplit A) {R : E → E}
    {g : FormalMultilinearSeries ℝ E E} (hg : HasFPowerSeriesAt R g 0) (der : fderiv ℝ R 0=A)
    (T : E →L[ℝ] E →L[ℝ] E) (model : jetOrder (fun u => R u-(A u+T u u)) 3) :
    let J := slowInput A+fastInput A
    let B := stableCorrection A T (slowInput A) (fastInput A)
    let Q := stableResonance A split T
    let base := chartSeries J B (fun _ => 0)
    formalStableChart A Q R (recursiveStableSeries A Q g base) := by
  intro J B Q base
  let p : FormalMultilinearSeries ℝ (stableDomain A) E := recursiveStableSeries A Q g base
  have pz : p 0=0 := recursiveStableSeries_low A Q g base (by decide)
  have init : p.partialSum 3=stableJetChart A T := by
    refine Eq.trans ?_ (chartSeries_base J B (fun _ => 0))
    funext v; apply Finset.sum_congr rfl; intro i hi
    rw [show p i=base i from recursiveStableSeries_low A Q g base (Finset.mem_range.mp hi)]
  refine ⟨pz,fun v => ?_,?_⟩
  · rw [show recursiveStableSeries A Q g base 1=base 1 from recursiveStableSeries_low A Q g base (by decide)]
    rfl
  intro k; change jetOrder (normalDefect A Q R (p.partialSum (k+3))) (k+3)
  induction k with
  | zero =>
    change jetOrder (normalDefect A Q R (p.partialSum 3)) 3
    rw [init]
    change jetOrder (fun v => fderiv ℝ (stableJetChart A T) v (normalVelocity A Q v)-R (stableJetChart A T v)) 3
    simpa only [normalVelocity_formula,Q] using stableJetChart_cubic A split R T model
  | succ k ih =>
    apply recursive_defect_step A split Q hg der p (by omega : 3≤k+3) _ (recursiveStableSeries_high A Q g base (by omega)) ih
    rw [←(chartTruncate_series p (k+3)).coeff_zero (fun _ => 0)]
    simp [chartTruncate,pz]
end
end Ericksen.Plane.CylinderModes
