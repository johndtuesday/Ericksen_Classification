import Ericksen.CenteredKillingTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On an actual incompressible fixed-spectrum germ, centered Euler matching
and the two scalar first integrals develop the specified noncritical source
rotation to a nonzero rotation about the specified spatial center. -/
theorem physical_rank_one_target {d : V} (f : BasedFrame d) (p q : V)
    (eu : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (y-p)=placed f.chart y-q) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,let T:=pullMetric (placed f.chart)
      0<coneRadius p x → 0<coneSpeed T p x → ∀ A : V,A≠0 →
      (∀ᶠ y in 𝓝 x,let Z:=(sphereRotation p A).field
        (∃ c : ℝ,c≠0 ∧ Z y=c • sphereField T p 1 y) ∧ Z y≠0 ∧
        along Z (coneReading T p) y=0 ∧ along Z (coneSpeed T p) y=0) →
      ∃ C : V,C≠0 ∧ ∀ᶠ y in 𝓝 x,
        fderiv ℝ (placed f.chart) y ((sphereRotation p A).field y)=(sphereRotation q C).field (placed f.chart y) := by
  let F:=placed f.chart;let T:=pullMetric F
  have meta:=rank_material_invariants f
  filter_upwards [eventually_eventually_nhds.mpr meta,eventually_eventually_nhds.mpr eu,
    f.chart.openSource.mem_nhds f.chart.hasBase] with x M E hx
  dsimp only
  intro hr hv A _ Z
  let g:=sphereRotation p A
  have center : g.field p=0:=by rw [sphere_rotation_field,sub_self,map_zero]
  apply develop_centered_rotation f.chart x hx p q A Z.self_of_nhds.2.1 E
  have R:=cone_frame_regular T p x hr hv (cone_pull_metric_regular M.self_of_nhds.1)
  filter_upwards [eventually_eventually_nhds.mpr M,eventually_eventually_nhds.mpr Z,
    (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
    R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with y met first ry vy
  apply orbit_strain_kills g y (coneFrame T p y) (cone_frame_orthogonal T p y ry vy).1 met.self_of_nhds.1
  apply level_rotation_strain_germ g T p y (diagonal d).trace (diagonal d).adjugate.trace center ry vy
    (met.mono fun z m=>cone_pull_metric_regular m.1) _ (first.mono fun z h=>⟨h.1,h.2.2⟩)
  filter_upwards [met] with z m
  exact ⟨by ext;exact pullMetric_symmetric ..,m.2⟩

/-- Matched pure dilations at a mark with any nonzero twist give a pair of
nonzero centered rotations on each nearby positive-radius, positive-speed
germ. Both commute with the original dilation in their own Euclidean ruler. -/
theorem twisting_dilations_common_rotation {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x))
    (tw : ∃ i,principalTwist f.axes i f.point≠0) :
    ∃ p q,D.field p=0 ∧ J.field q=0 ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,0<coneRadius p x → 0<coneSpeed (pullMetric (placed f.chart)) p x →
      ∃ A C : V,A≠0 ∧ C≠0 ∧ (∀ z,bracket D.field (sphereRotation p A).field z=0 ∧ bracket J.field (sphereRotation q C).field z=0) ∧
        (∀ᶠ y in 𝓝 x,fderiv ℝ (placed f.chart) y ((sphereRotation p A).field y)=(sphereRotation q C).field (placed f.chart y)) := by
  obtain ⟨p,q,dp,jq,lev⟩:=twisting_dilations_level_rotation f pos inj nk D J sd sj push tw
  obtain ⟨a,b,da,jb,eu⟩:=pure_dilation_euler_germ f nk D J sd sj push
  obtain ⟨_,_,ud,_⟩:=D.unique_center nk
  obtain ⟨_,_,uj,_⟩:=J.unique_center nk
  have ap:a=p:=(ud _ da).trans (ud _ dp).symm
  have bq:b=q:=(uj _ jb).trans (uj _ jq).symm
  subst a;subst b
  refine ⟨p,q,dp,jq,?_⟩
  filter_upwards [lev,physical_rank_one_target f p q eu] with x h t
  intro hr hv
  obtain ⟨A,na,_,law⟩:=h hr hv
  obtain ⟨C,nc,spatial⟩:=t hr hv A na law
  exact ⟨A,C,na,nc,fun z=>⟨(sphere_rotation_commutes D p A sd dp z).1,(sphere_rotation_commutes J q C sj jq z).1⟩,spatial⟩

end
end Ericksen.Plane.Dilation
