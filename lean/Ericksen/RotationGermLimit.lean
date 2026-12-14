import Ericksen.RotationGermTransport
import Ericksen.ReciprocalEquilibrium

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Varying the normalized translations while keeping both angular
matrices fixed preserves the matched inverse equation on a whole germ. -/
theorem rotation_push_at_limit {d : V} {S : ℕ → V → RulerData} {T : V → RulerData}
    (finite : ∀ n, ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (S n) x)
    (law : ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) T x)
    (initial : Tendsto (fun n => S n 0) atTop (𝓝 (T 0)))
    (A B : V →L[ℝ] V) {a b : ℕ → V} {u v : V}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (push : ∀ n, ∀ᶠ x in 𝓝 (0:V),
      fderiv ℝ (inverseProjection ∘ S n) x (B x+b n)=A (inverseProjection (S n x))+a n) :
    ∀ᶠ x in 𝓝 (0:V),
      fderiv ℝ (inverseProjection ∘ T) x (B x+v)=A (inverseProjection (T x))+u := by
  let P (q : (V × RulerData) × (V × V)) :=
    inverseDifferential d q.1.2 (B q.1.1+q.2.2) - (A (inverseProjection q.1.2)+q.2.1)
  have analytic : AnalyticOnNhd ℝ P univ := by
    intro q _
    have X : AnalyticAt ℝ (fun y : (V × RulerData) × (V × V) => y.1.2) q :=
      analyticAt_snd.comp analyticAt_fst
    have vv : AnalyticAt ℝ (fun y : (V × RulerData) × (V × V) => B y.1.1+y.2.2) q :=
      ((B.analyticAt _).comp (analyticAt_fst.comp analyticAt_fst)).add (analyticAt_snd.comp analyticAt_snd)
    apply AnalyticAt.sub _ (((A.analyticAt _).comp ((inverseProjection.analyticAt _).comp X)).add
      (analyticAt_fst.comp analyticAt_snd))
    have split (X : RulerData) (v : V) : inverseDifferential d X v=
        ∑ i,v i • inverseDifferential d X (basisVector i) := by
      conv_lhs => rw [←Cartesian.basis_sum v,map_sum]
      simp only [map_smul]
    conv => arg 2; ext y; rw [split]
    exact Finset.univ.analyticAt_sum fun i _ => (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp vv).smul
      ((inverseDifferential_analytic d _ _ trivial).comp X)
  have eq := ruler_identity_with_parameters initial (ha.prodMk_nhds hb) finite law P analytic (by
    intro n
    filter_upwards [finite n,push n] with x lx e
    rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw lx)).fderiv] at e
    exact sub_eq_zero.mpr e)
  filter_upwards [law,eq] with x lx e
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw lx)).fderiv]
  exact sub_eq_zero.mp e

/-- An inverse intertwining on a neighborhood of the physical target mark
implies forward intertwining on a neighborhood of the source mark. -/
theorem forward_push_of_inverse_germ (c : Chart) (s t : Generator 0)
    (push : ∀ᶠ y in 𝓝 (placed c c.base.coords),
      fderiv ℝ (inverseCoord c) y (t.field y)=s.field (inverseCoord c y)) :
    ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x) := by
  have rev := inverse_push_germ (reciprocalChart c) t s push
  change ∀ᶠ x in 𝓝 (inverseCoord c (placed c c.base.coords)), _ at rev
  rwa [show inverseCoord c (placed c c.base.coords)=c.base.coords from
    congrArg Material.coords (c.leftInv _ c.hasBase)] at rev

end
end Ericksen.Plane
