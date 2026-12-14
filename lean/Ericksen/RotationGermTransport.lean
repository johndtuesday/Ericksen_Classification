import Ericksen.RealizedRotationClosure

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian

/-- Analytic identities with moving finite-dimensional parameters persist
as identities of germs in the radius limit. No common domain for the input
germs is assumed. -/
theorem ruler_identity_with_parameters {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {d : V} {S : ℕ → V → RulerData} {T : V → RulerData} {v : ℕ → E} {w : E}
    (initial : Tendsto (fun n => S n 0) atTop (𝓝 (T 0))) (params : Tendsto v atTop (𝓝 w))
    (finite : ∀ n, ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (S n) x)
    (law : ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) T x)
    (P : (V × RulerData) × E → F) (reg : AnalyticOnNhd ℝ P univ)
    (eq : ∀ n, ∀ᶠ x in 𝓝 (0:V), P ((x,S n x),v n)=0) :
    ∀ᶠ x in 𝓝 (0:V), P ((x,T x),w)=0 := by
  obtain ⟨H,r,pr,near⟩ := analytic_endpoint_patch (cartesianRate d) (cartesianArcLift d) (T 0)
  have agree := near.self_of_nhds.2 T rfl law
  filter_upwards [ball_mem_nhds (0:V) pr,agree] with x hx ex
  rw [←ex]
  have cv : Tendsto (fun n => H (x,S n 0)) atTop (𝓝 (H (x,T 0))) :=
    (near.self_of_nhds.1 x hx).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds initial)
  apply tendsto_nhds_unique ((reg _ trivial).continuousAt.tendsto.comp
    ((tendsto_const_nhds.prodMk_nhds cv).prodMk_nhds params)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [initial.eventually near] with n hn
  have an : AnalyticOnNhd ℝ (fun y : V => P ((y,H (y,S n 0)),v n)) (ball 0 r) := by
    intro y hy
    exact (reg _ trivial).comp ((analyticAt_id.prod ((hn.1 y hy).comp
      (f := fun z : V => (z,S n 0)) (analyticAt_id.prod analyticAt_const))).prod analyticAt_const)
  apply Eq.symm
  apply an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:F)))
    (convex_ball _ _).isPreconnected (mem_ball_self pr) _ hx
  filter_upwards [hn.2 (S n) rfl (finite n),eq n] with z ez h
  simpa only [ez] using h

/-- Translating the origin and changing the length unit in both bodies
preserves the angular matrix of a Euclidean Killing generator. -/
def radiusGenerator (s : Generator 0) (p : V) (r : ℝ) : Generator 0 :=
  {s with translation := r⁻¹ • s.field p}

theorem radius_generator_field (s : Generator 0) (p x : V) {r : ℝ} (hr : r≠0) :
    (radiusGenerator s p r).field x=r⁻¹ • s.field (undilate p r x) := by
  simp only [radiusGenerator,Generator.field,zero_smul,zero_add,undilate,map_add,map_smul,
    smul_add,smul_smul,zero_mul,mul_zero,zero_smul,add_zero,inv_mul_cancel₀ hr,one_smul]
  abel

/-- The two normalized rotations intertwine through the actual inverse
placement near the origin, for every positive material radius. -/
theorem radius_inverse_push {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (push : ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    let F := inverseProjection ∘ radiusRulers f r
    ∀ᶠ x in 𝓝 (0:V), fderiv ℝ F x ((radiusGenerator t f.point r).field x)=
      (radiusGenerator s f.chart.base.coords r).field (F x) := by
  let D := undilate f.point r
  have pull : Tendsto D (𝓝 0) (𝓝 f.point) := by
    simpa [D,undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun z : V => f.point+r • z)).continuousAt (x:=0)).tendsto
  have base : inverseCoord f.chart f.point=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  filter_upwards [pull.eventually (inverse_push_germ f.chart s t push),
    pull.eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))] with x eq mem
  let F := inverseProjection ∘ radiusRulers f r
  have jac : fderiv ℝ F x=fderiv ℝ (inverseCoord f.chart) (D x) :=
    zoomMap_derivative _ _ hr.ne' ((f.chart.smoothInverse.contDiffAt
      (f.chart.openTarget.mem_nhds mem)).differentiableAt (by simp))
  have un : undilate f.chart.base.coords r (F x)=inverseCoord f.chart (D x) := by
    change f.chart.base.coords+r • r⁻¹ • (inverseCoord f.chart (D x)-inverseCoord f.chart f.point)=_
    rw [base,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]; abel
  change fderiv ℝ F x _=_
  rw [radius_generator_field _ _ _ hr.ne',radius_generator_field _ _ _ hr.ne',jac,map_smul,un]
  exact congrArg (fun v : V => r⁻¹ • v) eq

end
end Ericksen.Plane
