import Ericksen.ProperAnalyticTangent
import Ericksen.ProperBandCompactness
import Ericksen.MatchedAngularAlternatives
import Ericksen.AlignedTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- On a compact band off the rotating material axis, unbounded marked brackets
produce a nonaffine analytic translation tangent with an aligned logarithmic
cylinder at every mark of the limit ball. Both velocity limits are extracted
from physical matching at the fixed positive simple spectrum. -/
theorem proper_band_spiral {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ box : RulerBox d, ∀ (g : ℕ → BasedFrame d) (Y D : Generator 1) (q : V) (B : Set V),
    Y.field q=0 → IsCompact B → (∀ z∈B,Y.rotation z≠0) →
    (∀ n,(g n).chart.base.coords-q∈B) → (∀ n,brackets (g n).state≠0) →
    Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,
      fderiv ℝ (placed (g n).chart) x (Y.field x)=D.field (placed (g n).chart x)) →
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,Y.rotation u≠0 ∧
      Tendsto (fun n=>Y.field (g (φ n)).chart.base.coords) atTop (𝓝 u) ∧
      Tendsto (fun n=>D.field (g (φ n)).point) atTop (𝓝 v) ∧
      ∃ Q : AnalyticTranslationTangent box (g ∘ φ) (KillingData.generator (0,u)) (KillingData.generator (0,v)),
        Q.u=u ∧ Q.v=v ∧ ∀ y∈box.domain,
        ∃ a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v y,
          Nonempty (AlignedCylinder a.frame.chart Q.u Q.v) := by
  obtain ⟨box,tangent⟩:=proper_analytic_tangent (isolated_both_rulers pos inj).1 pos inj
  refine ⟨box,?_⟩
  intro g Y D q B cen compact off band nz high phys
  obtain ⟨φ,mono,u,v,nu,nv,spin,cu,cv⟩:=proper_band_velocity_limits pos g Y D q cen B compact off band
    (fun n=>(phys n).self_of_nhds)
  have base (f : BasedFrame d) : inverseCoord f.chart f.point=f.chart.base.coords:=
    congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  obtain ⟨Q,qu,qv⟩:=tangent (g ∘ φ) Y D u v nu nv (fun n=>nz _) (high.comp mono.tendsto_atTop)
    (by simpa only [base,Function.comp_apply] using cu) cv (fun n=>phys _)
  exact ⟨φ,mono,u,v,spin,cu,cv,Q,qu,qv,analytic_aligned_cylinder Q pos inj (fun n=>nz _)⟩

end
end Ericksen.Plane.Dilation
