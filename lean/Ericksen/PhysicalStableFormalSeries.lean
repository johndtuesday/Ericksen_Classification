import Ericksen.PhysicalRadialNormalJet
import Ericksen.ConvergentRadialNormalSeries
import Ericksen.StableRadiusAmplitudes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Local Frame Cartesian Compatibility

set_option maxHeartbeats 2400000 in
/-- A single formal stable parametrization for a stationary physical mixed cylinder.
Each partial sum has the required invariance error on the full pair of physical stable spaces. -/
theorem physical_formal_stable_chart {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (split : radialSplit A) (T : idealTangent (actualLocus d G H k l) o →L[ℝ]
      idealTangent (actualLocus d G H k l) o →L[ℝ] idealTangent (actualLocus d G H k l) o)
      (p : FormalMultilinearSeries ℝ (stableDomain A) (idealTangent (actualLocus d G H k l) o)),
      jetOrder (fun u => R u-(A u+T u u)) 3 ∧ p.partialSum 3=stableJetChart A T ∧
      formalStableChart A (stableResonance A split T) R p := by
  intro A R
  obtain ⟨split,T,model,_⟩ := physical_stable_radial_jet pos inj mem block mix rf zf C
  obtain ⟨ana,_,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  obtain ⟨p,base,tail⟩ := stable_formal_series_exists A split ana (ContinuousLinearMap.ext der) T model
  exact ⟨split,T,p,model,base,tail⟩
end
end Ericksen.Plane.CylinderModes
