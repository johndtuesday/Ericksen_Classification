import Ericksen.PhysicalCylinderChart
import Ericksen.RadialResonantProjection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Local Frame Cartesian Compatibility

set_option maxHeartbeats 2400000 in
/-- The stable quadratic normal chart for the actual radial field at a stationary mixed block.
The bound holds in a full neighborhood in the product of the two stable tangent spaces. -/
theorem physical_stable_radial_jet {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (split : radialSplit A) (T : idealTangent (actualLocus d G H k l) o →L[ℝ] idealTangent (actualLocus d G H k l) o →L[ℝ] idealTangent (actualLocus d G H k l) o), jetOrder (fun u => R u-(A u+T u u)) 3 ∧
      AnalyticAt ℝ (stableJetChart A T) 0 ∧ stableJetChart A T 0=0 ∧
      (∀ v : stableDomain A,fderiv ℝ (stableJetChart A T) 0 v=v.1.val+v.2.val) ∧
      jetOrder (fun v : stableDomain A => fderiv ℝ (stableJetChart A T) v
        (-v.1,(-2:ℝ) • v.2+stableResonance A split T v.1 v.1)-R (stableJetChart A T v)) 3 := by
  intro A R
  have split : radialSplit A := fun u => (physical_mixed_tangent_modes pos inj mem block mix rf zf u).2.2
  obtain ⟨ana,zero,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  obtain ⟨T,taylor⟩ := analytic_quadratic_expansion ana zero
  have expn : jetOrder (fun u => R u-(A u+T u u)) 3 := by simpa only [der] using taylor
  obtain ⟨analytic,mark,tangent⟩ := stableJetChart_at_origin A T
  exact ⟨split,T,expn,analytic,mark,tangent,stableJetChart_cubic A split R T expn⟩
end
end Ericksen.Plane.CylinderModes
