import Ericksen.ProperSimilarityRays

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Matched unit-rate generators with pure material dilation give the
inverse Euler relation in the rotating spatial ruler, at the actual centers. -/
theorem inverse_mixed_euler (c : Chart) (D Y : Generator 1) (pure : D.spin=0)
    (match_ : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (D.field x)=Y.field (placed c x)) :
    ∃ p q,D.field p=0 ∧ Y.field q=0 ∧ ∀ᶠ y in 𝓝 (placed c c.base.coords),
      fderiv ℝ (inverseCoord c) y (Y.field y)=inverseCoord c y-p := by
  obtain ⟨p,dp,_,_⟩:=D.unique_center one_ne_zero
  obtain ⟨q,yq,_,_⟩:=Y.unique_center one_ne_zero
  have field (z : V) : D.field z=z-p:=by simp [proper_centered_velocity D p z dp,D.rotation_eq_cross,pure]
  let G:=inverseCoord c
  have mem:=c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have tend:=(c.smoothInverse.contDiffAt mem).continuousAt.tendsto
  have left : G (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  change Tendsto G _ (𝓝 (G (placed c c.base.coords))) at tend;rw [left] at tend
  refine ⟨p,q,dp,yq,?_⟩
  filter_upwards [mem,tend.eventually match_] with y hy h
  have back : placed c (G y)=y:=congrArg Current.coords (c.rightInv _ hy)
  rw [back] at h
  rw [←h,←mat_action,←mat_action,mulVec_mulVec,mul_eq_one_comm.mp (chart_forward_inverse_matrix c hy),one_mulVec,field]

/-- For the physical reciprocal placement of a pure/rotating pair, the
Cartesian Laplacian equals twice the sum of the actual inverse pressure
derivative along the generator and the fixed inverse trace. The centered
squared norm has exact degree two along each local logarithmic-spiral ray. -/
theorem physical_mixed_radius_current {d : V} (f : BasedFrame d) (D Y : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=Y.field (placed f.chart x)) :
    ∃ p q P,D.field p=0 ∧ Y.field q=0 ∧ pressureBalances (pullMetric (inverseCoord f.chart)) P f.point ∧
      ∀ᶠ x in 𝓝 f.point,let G:=inverseCoord f.chart;let Q:=fun y=>dot (G y-p) (G y-p)
        shearLaplacian Q x=2*(fderiv ℝ P x (Y.field x)+(diagonal d).adjugate.trace) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y q x t)=Real.exp (2*t)*Q x := by
  obtain ⟨p,q,dp,yq,law⟩:=inverse_mixed_euler f.chart D Y sd push
  obtain ⟨_,P,_,bal⟩:=metric_pressures_of_incompressible f.chart f.inc
  have target : ∀ᶠ y in 𝓝 f.point,y∈f.chart.target:=f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)
  have reg : ∀ᶠ y in 𝓝 f.point,ContDiffAt ℝ 2 (inverseCoord f.chart) y:=
    target.mono fun y hy=>(f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).of_le (by decide)
  refine ⟨p,q,P,dp,yq,bal,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr law,eventually_eventually_nhds.mpr reg,
    pressure_reads_force bal,f.frame,inverse_gram_strain_germ f.chart f.inc.1] with x h r press frame gram
  dsimp only
  have tr : (pullMetric (inverseCoord f.chart) x).trace=(diagonal d).adjugate.trace:=by
    rw [gram,frame.2.2.1,BlockStress.adjugate_conj _ _ frame.2.1]
    exact OrbitPair.trace_orthogonal _ _ frame.2.1
  exact ⟨by rw [mixed_radius_laplacian p x Y r.self_of_nhds h,tr,press.2],
    (mixed_radius_ray p q x Y yq ((r.and h).mono fun _ z=>⟨z.1.differentiableAt (by decide),z.2⟩)).mono fun _ z=>z.2⟩

/-- With the pure dilation in the spatial ruler, the same mixed identity
uses the forward material pressure and forward trace. Both orientations
thus follow from their respective original pressure balance. -/
theorem physical_forward_mixed_radius {d : V} (f : BasedFrame d) (Y D : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∃ p q P,Y.field q=0 ∧ D.field p=0 ∧ pressureBalances (pullMetric (placed f.chart)) P f.chart.base.coords ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,let G:=placed f.chart;let Q:=fun y=>dot (G y-p) (G y-p)
        shearLaplacian Q x=2*(fderiv ℝ P x (Y.field x)+(diagonal d).trace) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y q x t)=Real.exp (2*t)*Q x := by
  obtain ⟨q,yq,_,_⟩:=Y.unique_center one_ne_zero
  obtain ⟨p,dp,_,_⟩:=D.unique_center one_ne_zero
  have law:=push.mono fun y h=>h.trans (show D.field (placed f.chart y)=placed f.chart y-p by
    simp [proper_centered_velocity D p _ dp,D.rotation_eq_cross,sd])
  obtain ⟨P,_,bal,_⟩:=metric_pressures_of_incompressible f.chart f.inc
  refine ⟨p,q,P,yq,dp,bal,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr law,eventually_eventually_nhds.mpr (rank_material_invariants f),
    pressure_reads_force bal] with x h r press
  dsimp only
  exact ⟨by rw [mixed_radius_laplacian p x Y (r.self_of_nhds.1.of_le (by decide)) h,r.self_of_nhds.2.2.1,press.2],
    (mixed_radius_ray p q x Y yq ((r.and h).mono fun _ z=>⟨z.1.1.differentiableAt (by decide),z.2⟩)).mono fun _ z=>z.2⟩

end
end Ericksen.Plane.Dilation
