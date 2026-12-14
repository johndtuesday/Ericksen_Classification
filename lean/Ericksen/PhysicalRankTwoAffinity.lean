import Ericksen.RankExceptionalContinuation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- With the affine pressure pair on the material germ, each nearby adapted
rank-two ray has a full Cartesian neighborhood of affine agreement.
The marked value itself can have zero shear or zero Cramer determinant. -/
theorem realized_rank_two_affine {d : V} (f : BasedFrame d) (p q : V)
    (eu : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (pair : realizedPressurePair f p q (2*(diagonal d).trace) (2*(diagonal d).adjugate.trace)) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ hx : x∈f.chart.source,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
      let T:=pullMetric (placed f.chart);let G:=sphereGram T p r E
      0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)≠0 →
      affinePositive (f.chart.rebase x hx) := by
  let F:=placed f.chart;let T:=pullMetric F;let R:=materialRankMap T p
  let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
  obtain ⟨N,o,mem,_,jac⟩:=f.inc.1
  have parallel:=realized_rank_parallel f p q eu pair
  filter_upwards [eventually_eventually_nhds.mpr (rank_material_invariants f),eventually_eventually_nhds.mpr eu,
    eventually_eventually_nhds.mpr parallel,o.mem_nhds mem] with x near law flat hxN
  intro hx r hr E ort pt
  dsimp only
  intro pos zero transverse
  have me:=near.self_of_nhds
  have rr : 0<coneRadius p x:=by rw [pt,(cone_radius_ray p hr E ort).1];exact hr
  have coord:=physical_rank_coordinates T p hr E ort
  change rankCoordinates T p r E=R (p+r • E 0) at coord;rw [←pt] at coord
  have det : (chartJac F x).det=1:=by rw [chartJac_eq (F:=F) (me.1.differentiableAt (by decide))];exact jac x hxN
  have positive : 0<(R x).1:=by
    rw [←coord];exact positive_spherical_gram p r E ort (pt ▸ me.1.differentiableAt (by decide)) (pt ▸ det)
  have speed : 0<(R x).2:=by
    rw [←coord];change 0<gradientSquare (sphereGram T p r E)
    change angularCovector (sphereGram T p r E) 1=0 at zero
    simp only [gradientSquare,Fin.sum_univ_two,zero,zero_pow (by decide : 2≠0),add_zero]
    exact sq_pos_of_pos pos
  have vv : 0<coneSpeed T p x:=by
    change 0<(coneSpeed T p x)^2 at speed
    have nn : 0≤coneSpeed T p x:=Real.sqrt_nonneg _;nlinarith
  have openR:=rank_ray_submersion p q r hr E ort (pt ▸ me.1) (pt ▸ law) pos zero transverse
  rw [←pt] at openR
  apply affine_of_parallel_germ _ x hx
  apply rank_parallel_neighborhood T R x L K (near.mono fun y h=>cone_pull_metric_regular h.1) openR
    (material_rank_smooth T p x rr vv (cone_pull_metric_regular me.1)).continuousAt positive.ne' speed
  filter_upwards [flat,((cone_radial_regular p x rr).1.continuousAt.tendsto.eventually (eventually_gt_nhds rr))] with y fy ry
  exact fy ry

/-- Rank two implies positive affine agreement on a neighborhood of the
original ray for matched pure dilations with common nonzero rate and simple
positive spectrum. Both centers belong to the same pair of generators. -/
theorem matched_rank_two_affine {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) :
    ∃ p q,D.field p=0 ∧ J.field q=0 ∧
    ∀ᶠ x in 𝓝 f.chart.base.coords,∀ hx : x∈f.chart.source,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
      let T:=pullMetric (placed f.chart);let G:=sphereGram T p r E
      0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)≠0 →
      affinePositive (f.chart.rebase x hx) := by
  obtain ⟨p,q,S,U,dp,jq,pair,_,rank⟩:=matched_rank_affine_pressures f pos inj nk D J sd sj push
  obtain ⟨p',q',d',j',eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have pe:p'=p:=(ud _ d').trans (ud _ dp).symm
  have qe:q'=q:=(uj _ j').trans (uj _ jq).symm
  subst p';subst q'
  refine ⟨p,q,dp,jq,?_⟩
  by_cases both : S=2*(diagonal d).trace ∧ U=2*(diagonal d).adjugate.trace
  · rw [both.1,both.2] at pair
    exact realized_rank_two_affine f p q eu pair
  · filter_upwards [rank] with x h
    intro hx r hr E ort pt
    dsimp only
    intro a b c
    obtain ⟨s,u,_⟩:=h r hr E ort pt a b c
    exact (both ⟨s,u⟩).elim

end
end Ericksen.Plane.Dilation
