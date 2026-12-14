import Ericksen.CylinderIdealTangent
import Ericksen.NormalizedMeridianBracket

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Directional differentiation of an ambient function along an ambient state field. -/
def lieReading (f : E → F) (V : E → E) (x : E) := fderiv ℝ f x (V x)

/-- Directional readings are analytic for analytic functions and analytic fields. -/
theorem lieReading_analytic {f : E → F} {V : E → E} {p : E}
    (af : AnalyticAt ℝ f p) (av : AnalyticAt ℝ V p) : AnalyticAt ℝ (lieReading f V) p :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp (af.fderiv.prod av)

/-- At a fixed point of the field the Hessian term in the derivative of a
directional reading vanishes. The function itself may have a nonzero differential. -/
theorem fixed_lie_derivative {f : E → F} {V : E → E} {p : E}
    (af : AnalyticAt ℝ f p) (av : DifferentiableAt ℝ V p) (fixed : V p=0) (u : E) :
    fderiv ℝ (lieReading f V) p u = fderiv ℝ f p (fderiv ℝ V p u) := by
  unfold lieReading
  rw [fderiv_clm_apply af.fderiv.differentiableAt av]
  simp [ContinuousLinearMap.comp_apply,fixed]

/-- A velocity is realized by a curve staying on the actual set near time zero.
Only its derivative at zero is required. -/
def realizedVelocity (S : Set E) (x v : E) : Prop :=
  ∃ γ : ℝ → E, γ 0=x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), γ t∈S

/-- Every curve velocity on the actual set annihilates the local vanishing ideal. -/
theorem realized_in_tangent {S : Set E} {x v : E} (real : realizedVelocity S x v) :
    v∈idealTangent S x := by
  rintro f af van
  obtain ⟨γ,mark,jet,inside⟩ := real
  have tend : Tendsto γ (𝓝 (0:ℝ)) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨mark ▸ jet.continuousAt.tendsto,inside⟩
  have eq : f ∘ γ =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := tend.eventually van
  have df := (mark.symm ▸ af.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 jet
  simpa [mark] using df.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq eq)

/-- A field tangent to the analytic vanishing ideal at the nearby actual states
carries a locally vanishing scalar function into another vanishing germ. -/
theorem lie_vanishes {S : Set E} {p : E} {f : E → ℝ} {V : E → E}
    (af : AnalyticAt ℝ f p) (zero : ∀ᶠ x in 𝓝[S] p, f x=0)
    (tangent : ∀ᶠ x in 𝓝[S] p, V x∈idealTangent S x) :
    ∀ᶠ x in 𝓝[S] p, lieReading f V x=0 := by
  have openZero := eventually_nhdsWithin_iff.mp zero
  have germs : ∀ᶠ x in 𝓝[S] p, ∀ᶠ y in 𝓝 x, y∈S → f y=0 := (eventually_eventually_nhds.mpr openZero).filter_mono nhdsWithin_le_nhds
  filter_upwards [germs,af.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,tangent] with x localZero analytic mem
  exact mem f analytic (eventually_nhdsWithin_iff.mpr localZero)

/-- At an equilibrium the linearized ambient field preserves the entire ideal
tangent. Realizing each tangent vector by a curve is unnecessary. -/
theorem fixed_field_preserves {S : Set E} {p : E} {V : E → E}
    (av : AnalyticAt ℝ V p) (fixed : V p=0)
    (tangent : ∀ᶠ x in 𝓝[S] p, V x∈idealTangent S x) :
    ∀ u∈idealTangent S p, fderiv ℝ V p u∈idealTangent S p := by
  intro u hu f af van
  rw [←fixed_lie_derivative af av.differentiableAt fixed]
  exact hu _ (lieReading_analytic af av) (lie_vanishes af van tangent)

/-- Restriction of the ambient derivative to the ideal tangent at a stationary state. -/
def tangentOperator (S : Set E) (p : E) (V : E → E)
    (preserves : ∀ u∈idealTangent S p, fderiv ℝ V p u∈idealTangent S p) :
    idealTangent S p →ₗ[ℝ] idealTangent S p :=
  (fderiv ℝ V p).toLinearMap.restrict preserves

/-- Differentiate the affine bracket identity at a common fixed point. It is
enough that the bracket identity holds on the actual set as a germ at p. -/
theorem ideal_bracket_at_fixed [CompleteSpace E] {S : Set E} {p : E} {R Z : E → E}
    (ar : AnalyticAt ℝ R p) (az : AnalyticAt ℝ Z p) (rf : R p=0) (zf : Z p=0)
    (br : ∀ᶠ x in 𝓝[S] p, lieReading Z R x-lieReading R Z x=Z x)
    {u : E} (hu : u∈idealTangent S p) :
    fderiv ℝ Z p (fderiv ℝ R p u)-fderiv ℝ R p (fderiv ℝ Z p u)=fderiv ℝ Z p u := by
  have eq := tangent_identity hu ((lieReading_analytic az ar).sub (lieReading_analytic ar az)) az br
  change fderiv ℝ (fun x => lieReading Z R x-lieReading R Z x) p u=_ at eq
  rw [fderiv_sub (lieReading_analytic az ar).differentiableAt
    (lieReading_analytic ar az).differentiableAt,ContinuousLinearMap.sub_apply,
    fixed_lie_derivative az ar.differentiableAt rf,fixed_lie_derivative ar az.differentiableAt zf] at eq
  exact eq

end
end Ericksen.Plane.CylinderModes
