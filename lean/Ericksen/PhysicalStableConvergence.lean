import Ericksen.PhysicalStableFormalSeries
import Ericksen.RealizedStableRecursion

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Local Frame Cartesian Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A positive-radius representative for the specified quadratic normal velocity. -/
theorem analytic_stable_series (A : E →L[ℝ] E) (split : radialSplit A) {R : E → E}
    (ana : AnalyticAt ℝ R 0) (der : fderiv ℝ R 0=A) (T : E →L[ℝ] E →L[ℝ] E)
    (model : jetOrder (fun u => R u-(A u+T u u)) 3) :
    ∃ p : FormalMultilinearSeries ℝ (stableDomain A) E,
      formalStableChart A (stableResonance A split T) R p ∧ 0<p.radius ∧ p.partialSum 3=stableJetChart A T := by
  obtain ⟨g,hg⟩ := ana
  let J := slowInput A+fastInput A
  let B := stableCorrection A T (slowInput A) (fastInput A)
  let Q := stableResonance A split T
  let base := chartSeries J B (fun _ => 0)
  let p : FormalMultilinearSeries ℝ (stableDomain A) E := recursiveStableSeries A Q g base
  refine ⟨p,recursiveStableSeries_formal A split hg der T model,recursiveStableSeries_radius A Q g hg.radius_pos base rfl,?_⟩
  refine Eq.trans ?_ (chartSeries_base J B (fun _ => 0))
  funext v; apply Finset.sum_congr rfl; intro i hi
  rw [show p i=base i from recursiveStableSeries_low A Q g base (Finset.mem_range.mp hi)]

set_option maxHeartbeats 3000000 in
/-- The physical stationary mixed-block hypotheses alone yield a convergent stable radial series. -/
theorem physical_positive_stable_series {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
      (p : FormalMultilinearSeries ℝ (stableDomain A) (idealTangent (actualLocus d G H k l) o)),
      formalStableChart A Q R p ∧ 0<p.radius := by
  intro A R
  obtain ⟨split,T,taylor,_⟩ := physical_stable_radial_jet pos inj mem block mix rf zf C
  obtain ⟨ana,_,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  obtain ⟨p,fm,rad,_⟩ := analytic_stable_series A split ana (ContinuousLinearMap.ext der) T taylor
  exact ⟨_,p,fm,rad⟩

set_option maxHeartbeats 3000000 in
/-- Exact analytic radial conjugacy on a neighborhood in the two stable tangent spaces
of the actual mixed cylindrical mark. The equation is for the free field in the containing chart. -/
theorem physical_analytic_stable_chart {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A), AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      (∀ v : stableDomain A, fderiv ℝ F 0 v=v.1.val+v.2.val) ∧
      ∀ᶠ v in 𝓝 0,fderiv ℝ F v (-v.1,(-2:ℝ) • v.2+Q v.1 v.1)=R (F v) := by
  intro A R
  obtain ⟨Q,p,fm,rad⟩ := physical_positive_stable_series pos inj mem block mix rf zf C
  exact ⟨p.sum,Q,convergent_stable_normal_chart A Q (physical_chart_field_laws pos inj C 0 rf).1 fm rad⟩

end
end Ericksen.Plane.CylinderModes
