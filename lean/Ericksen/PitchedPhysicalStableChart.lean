import Ericksen.PitchedPhysicalBracket
import Ericksen.StableChartCapture
import Ericksen.PhysicalAxialRigidity

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Compatibility

/-- The regular containing chart exists for the physical pitch-varying
locus even at a singular mark. Its free fields have the measured tangent
linearizations whenever the respective physical field vanishes. -/
theorem pitched_chart_field_laws {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (C : IdealTangentChart (screwLocus d G H k l) o)
    (i : Fin 2) (fixed : screwStateField d G i o=0) :
    let F := chartField C (screwStateField d G i)
    AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      (∀ v,fderiv ℝ F 0 v=pitchedOperator pos inj G H k l o i fixed v) ∧
      ∀ᶠ x in 𝓝[screwLocus d G H k l] o,fderiv ℝ C.chart x (screwStateField d G i x)=(F (C.project (x-o))).val := by
  intro F
  have rate := chart_field_jet C (screw_state_field_analytic d G i o)
  refine ⟨rate.1,?_,fun v=>(rate.2 v).trans (C.retract (pitchedOperator pos inj G H k l o i fixed v)),?_⟩
  · change C.project (screwStateField d G i (C.chart.symm 0))=0
    rw [tangent_chart_origin,fixed,map_zero]
  · exact chart_field_actual C fun x hx=>realized_in_tangent (pitched_field_velocity pos inj hx i)

/-- For a finite-dimensional analytic field with a split linearization of
weights minus two, minus one, plus one, the convergent resonant chart traps
all sufficiently small forward trajectories, including in zero-dimensional
stable or unstable spaces. -/
theorem analytic_split_trapped_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (R : E → E) (ana : AnalyticAt ℝ R 0) (fixed : R 0=0)
    (A : E →L[ℝ] E) (der : fderiv ℝ R 0=A) (split : radialSplit A) :
    ∃ (F : stableDomain A → E) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A),
      AnalyticAt ℝ F 0 ∧ F 0=0 ∧ (∀ v : stableDomain A,fderiv ℝ F 0 v=v.1.val+v.2.val) ∧
      trappedRadialLift F R (fun u=>(-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) := by
  obtain ⟨T,model⟩ := analytic_quadratic_expansion ana fixed
  rw [der] at model
  obtain ⟨p,formal,rad,_⟩ := analytic_stable_series A split ana der T model
  let Q := stableResonance A split T
  obtain ⟨pa,pz,tan,law⟩ := convergent_stable_normal_chart A Q ana formal rad
  exact ⟨p.sum,Q,pa,pz,tan,stable_chart_trapped_lift A split (der ▸ ana.hasStrictFDerivAt) fixed pa pz tan _ law⟩

/-- The one remaining linear reconstruction hypothesis for the enlarged
physical tangent. It asks for an injective reading of the five meridional and
two pitch coefficients, intertwining the physical radial operator. -/
def screwTangentReading {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (o : AugmentedIndex ⊕ Fin 2 → ℝ) (rf : screwStateField d G 0 o=0) : Prop :=
  ∃ read : idealTangent (screwLocus d G H k l) o →ₗ[ℝ] ((Fin 5 ⊕ Fin 2) → ℝ),
    Function.Injective read ∧ (∀ u i,read u (.inr i)=u.val (.inr i)) ∧
    ∀ u i,read (pitchedOperator pos inj G H k l o 0 rf u) i=pitchedWeight i*read u i

set_option maxHeartbeats 3000000 in
/-- At a stationary physical state the seven-coordinate reading yields an
actual convergent and trapping stable chart for the projected radial field.
The chart construction requires no assumption on the pressure slope. -/
theorem pitched_locus_trapped_chart {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (C : IdealTangentChart (screwLocus d G H k l) o) (rf : screwStateField d G 0 o=0)
    (reading : screwTangentReading pos inj G H k l o rf) :
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    ∃ (F : stableDomain A → idealTangent (screwLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A),
      AnalyticAt ℝ F 0 ∧ F 0=0 ∧ (∀ v : stableDomain A,fderiv ℝ F 0 v=v.1.val+v.2.val) ∧
      trappedRadialLift F (chartField C (screwStateField d G 0)) (fun u=>(-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) := by
  intro A
  obtain ⟨read,faith,_,action⟩ := reading
  have split : radialSplit A := pitched_tangent_splits read faith action
  obtain ⟨ana,zero,der,_⟩ := pitched_chart_field_laws pos inj C 0 rf
  exact analytic_split_trapped_chart _ ana zero A (ContinuousLinearMap.ext der) split

end
end Ericksen.Plane.CylinderModes
