import Ericksen.NonprincipalOrbitMetric
import Ericksen.MaterialTranslationDevelopment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- On a C³ mixed germ with fixed trace pair and determinant, a
nonprincipal velocity at the mark and local axial first integral force the
axial rotation to kill the pullback metric on a neighborhood of the mark. -/
theorem mixed_metric_killing_germ {G : V → V} (Y : Generator 1) (x p q : V) (cen : Y.field q=0)
    (reg : ContDiffAt ℝ 3 G x)
    (inv : ∀ᶠ y in 𝓝 x,tracePair (pullMetric G y)=tracePair (pullMetric G x) ∧
      (pullMetric G y).det=(pullMetric G x).det)
    (eu : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p)
    (np : ¬∃ a : ℝ,(pullMetric G x).mulVec (Y.field x)=a • Y.field x)
    (ax : ∀ᶠ y in 𝓝 x,fderiv ℝ (fun z=>dot (G z-p) (G z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∀ᶠ y in 𝓝 x,Tilt.kills (Tilt.derivativeMetric G) (sphereRotation q Y.spin).field y := by
  let T:=pullMetric G;let g:=sphereRotation q Y.spin
  have cont (y : V) (h : ContDiffAt ℝ 3 G y) : ContinuousAt T y:=
    continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>(cone_pull_metric_regular h i j).continuousAt
  have nonpr:=nonprincipal_column_open (cont x reg) (similarity_field_derivative Y x).continuousAt np
  have sm:=reg.eventually (by norm_num)
  filter_upwards [nonpr,sm,eventually_eventually_nhds.mpr inv,eventually_eventually_nhds.mpr (sm.and eu),
    eventually_eventually_nhds.mpr ax] with y n r iv e a
  apply axial_metric_kills g y r
  apply axial_metric_germ g T y (Y.field y) (cont y r) n
  · filter_upwards [iv] with z iz
    exact ⟨by ext i j;exact pullMetric_symmetric ..,iz.1.trans iv.self_of_nhds.1.symm,iz.2.trans iv.self_of_nhds.2.symm⟩
  · exact mixed_column_transport Y y p q cen (e.mono fun z h=>⟨h.1.differentiableAt (by decide),h.2⟩) a

/-- The reconstructed rotation develops to an actual spatial Euclidean
Killing generator on the original chart, with no dimension estimate. -/
theorem mixed_nonprincipal_development (c : Chart) (Y : Generator 1) (p q : V) (cen : Y.field q=0)
    (inv : ∀ᶠ y in 𝓝 c.base.coords,tracePair (pullMetric (placed c) y)=tracePair (pullMetric (placed c) c.base.coords) ∧
      (pullMetric (placed c) y).det=(pullMetric (placed c) c.base.coords).det)
    (eu : ∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y (Y.field y)=placed c y-p)
    (np : ¬∃ a : ℝ,(pullMetric (placed c) c.base.coords).mulVec (Y.field c.base.coords)=a • Y.field c.base.coords)
    (ax : ∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (fun z=>dot (placed c z-p) (placed c z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∃ Z : Generator 0,∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y ((sphereRotation q Y.spin).field y)=Z.field (placed c y) := by
  have reg : ContDiffAt ℝ 3 (placed c) c.base.coords:=(c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  apply develop_local_metric_killing c (sphereRotation q Y.spin).field
  exact (mixed_metric_killing_germ Y _ p q cen reg inv eu np ax).mono fun y h=>⟨(similarity_field_derivative _ _).differentiableAt,h⟩

/-- The nonprincipal physical criterion of I.2.3 for a material rotating
generator and pure spatial generator with their actual specified centers. -/
theorem mixed_nonprincipal_rotation {d : V} (f : BasedFrame d) (Y D : Generator 1) (q p : V)
    (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (np : ¬∃ a : ℝ,(pullMetric (placed f.chart) f.chart.base.coords).mulVec (Y.field f.chart.base.coords)=a • Y.field f.chart.base.coords)
    (ax : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∃ Z : Generator 0,forwardMatch f (sphereRotation q Y.spin) Z := by
  have tp:=based_material_trace_pair f
  have det:=(rank_material_invariants f).mono fun _ h=>h.2.1
  apply mixed_nonprincipal_development f.chart Y p q cen _ _ np ax
  · exact (tp.and det).mono fun y h=>⟨h.1.trans tp.self_of_nhds.symm,h.2.trans det.self_of_nhds.symm⟩
  · exact push.mono fun y e=>e.trans (by simp [proper_centered_velocity D p _ dp,D.rotation_eq_cross,pure])

end
end Ericksen.Plane.Dilation
