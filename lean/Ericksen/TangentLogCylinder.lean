import Ericksen.PrincipalParameters

namespace Ericksen.Plane
noncomputable section
open Filter Set Topology Local Phase Frame OrbitPair

/-- Every nonaffine physical translation chart with nonzero material translation
agrees near its marked point with a logarithmic cylinder of volume ratio one. -/
theorem physical_tangent_log_cylinder {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    ∃ (A M K E R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E=1),
      listedFamily a.frame.chart (.logCylinder A M K E R₀ hA hR vol) := by
  obtain ⟨block⟩:=tangent_transverse_block a nu
  obtain ⟨angle⟩:=angle_of_transverse_block block
  obtain ⟨p⟩:=coordinates_of_principal_angle angle
  exact listed_of_principal_coordinates p (a.nonaffine_forward _ a.frame.chart.hasBase)

/-- On the analytic limiting box every mark has an actual translation chart
and local F5 family agreement on that same chart. -/
theorem analytic_tangent_log_cylinder {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (positive : ∀ i,0<d i) (distinct : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) :
    ∀ y∈box.domain,∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y,
      ∃ (A M K E R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E=1),
        listedFamily a.frame.chart (.logCylinder A M K E R₀ hA hR vol) := by
  intro y hy
  obtain ⟨a⟩:=q.physical_chart positive distinct nz hy
  exact ⟨a,physical_tangent_log_cylinder a q.material_nonzero⟩

/-- At fixed positive simple spectrum with isolated zero brackets, a sequence of
matched physical frames with diverging brackets and two-sided speed bounds
has an analytic translation tangent with local F5 agreement at every mark. -/
theorem high_bracket_log_cylinder (d : Vec 3) (iso : IsolatedBrackets d) (positive : ∀ i,0<d i)
    (distinct : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d,
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ),0<ε →
    (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) →
    ∃ q : AnalyticTranslationTangent box g s t,∀ y∈box.domain,
      ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y,
        ∃ (A M K E R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E=1),
          listedFamily a.frame.chart (.logCylinder A M K E R₀ hA hR vol) := by
  obtain ⟨box,existsTangent⟩:=analytic_high_bracket_tangent d iso positive distinct
  refine ⟨box,?_⟩
  intro g nz high s t ε B pos band matchField
  obtain ⟨q⟩:=existsTangent g nz high s t ε B pos band matchField
  exact ⟨q,analytic_tangent_log_cylinder q positive distinct nz⟩

end
end Ericksen.Plane
