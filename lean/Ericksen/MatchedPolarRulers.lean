import Ericksen.PhysicalSourceBracketGauge

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The same proper generator in a rotated source ruler with a fixed origin. -/
def polarRulerGenerator (Y : Generator 1) (U : Mat) : Generator 1 where
  translation:=U.transpose.mulVec Y.translation
  rotation:=(Cartesian.linear U.transpose).comp (Y.rotation.comp (Cartesian.linear U))
  skew:=by
    intro v w
    have adj (a b : V) : dot (U.transpose.mulVec a) b=dot a (U.mulVec b):=by
      change dotProduct _ _=dotProduct _ _;rw [dotProduct_mulVec,mulVec_transpose]
    change dot (U.transpose.mulVec (Y.rotation (U.mulVec v))) w+dot v (U.transpose.mulVec (Y.rotation (U.mulVec w)))=0
    rw [adj,show dot v (U.transpose.mulVec (Y.rotation (U.mulVec w)))=dot (Y.rotation (U.mulVec w)) (U.mulVec v) from
      (dotProduct_comm ..).trans (adj _ _)]
    rw [show dot (Y.rotation (U.mulVec w)) (U.mulVec v)=dot (U.mulVec v) (Y.rotation (U.mulVec w)) from dotProduct_comm ..]
    exact Y.skew _ _

/-- The posed generator intertwines exactly under the source rotation, including
the translational component. -/
theorem polar_ruler_generator_field (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (x : V) :
    U.mulVec ((polarRulerGenerator Y U).field x)=Y.field (U.mulVec x) := by
  change U.mulVec ((1:ℝ) • x+U.transpose.mulVec (Y.rotation (U.mulVec x))+U.transpose.mulVec Y.translation)=_
  simp [Generator.field,mulVec_add,mulVec_mulVec,mul_eq_one_comm.mp ort]

/-- Finite translation along a pair of proper similarity flows preserves the
physical matching equation on the transported open germ. -/
theorem polar_transport_match (Y D : Generator 1) (q : V) (cy : Y.field 0=0) (cd : D.field q=0)
    (F : V→V) (x : V) (t : ℝ)
    (law : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ F z ∧ fderiv ℝ F z (Y.field z)=D.field (F z)) :
    ∀ᶠ y in 𝓝 (properRay Y 0 x t),DifferentiableAt ℝ (polarTransport Y D q t F) y ∧
      fderiv ℝ (polarTransport Y D q t F) y (Y.field y)=D.field (polarTransport Y D q t F y) := by
  let A:=fun y=>properRay Y 0 y (-t)
  let B:=fun z=>properRay D q z t
  have back : Tendsto A (𝓝 (properRay Y 0 x t)) (𝓝 x):=by
    simpa only [A,polar_ray_back] using (proper_ray_position Y 0 (-t) (properRay Y 0 x t)).continuousAt.tendsto
  filter_upwards [back.eventually law] with y hy
  have chain:=(proper_ray_position D q t (F (A y))).comp y (hy.1.hasFDerivAt.comp y (proper_ray_position Y 0 (-t) y))
  refine ⟨chain.differentiableAt,?_⟩
  change fderiv ℝ (B ∘ F ∘ A) y (Y.field y)=D.field (B (F (A y)))
  rw [chain.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  rw [←matrix_action (sphereRotation 0 Y.spin) (-t) (Y.field y),←proper_ray_velocity Y 0 y cy (-t),show fderiv ℝ F (A y) (Y.field (A y))=_ from hy.2,←matrix_action]
  exact (proper_ray_velocity D q (F (A y)) cd t).symm

/-- A realized lifted shell supplies the same two matched generators at every
developed physical mark. The statement refers to a neighborhood of the mark in the
rotated Cartesian source ruler, not just derivatives along a polar surface. -/
theorem developed_frame_match {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ s,(S s).base=materialShellMark c.sourceCenter U 1 s ∧ materialRealizedGerm d c (S s)) (x : V) :
    ∀ᶠ y in 𝓝 (g.frame x).chart.base.coords,fderiv ℝ (placed (g.frame x).chart) y ((polarRulerGenerator c.material U).field y)=
      c.spatial.field (placed (g.frame x).chart y) := by
  let s:=tubeShellLabel ω x
  let t:=tubeLogPolar x 1
  obtain ⟨f,mk,gr,pose⟩:=g.shell x
  obtain ⟨a,ma,_,law,ga⟩:=section_marked_rep c (S s) (phys s).1 (phys s).2
  have agree : placed f.chart =ᶠ[𝓝 f.chart.base.coords] placed a.chart:=by
    have eq:=Germ.coe_eq.mp (gr.2.symm.trans ga.2)
    simpa only [id,(phys s).1,←mk,s] using eq
  have loc : ∀ᶠ z in 𝓝 f.chart.base.coords,DifferentiableAt ℝ (placed f.chart) z ∧
      fderiv ℝ (placed f.chart) z (c.material.field z)=c.spatial.field (placed f.chart z):=by
    have same : a.chart.base.coords=f.chart.base.coords:=ma.trans mk.symm
    rw [same] at law
    filter_upwards [f.chart.openSource.mem_nhds f.chart.hasBase,agree,agree.fderiv (𝕜:=ℝ),law] with z hz eq de hl
    exact ⟨(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hz)).differentiableAt (by simp),by rw [de,eq,hl]⟩
  have pos : properRay c.material 0 f.chart.base.coords t=U.mulVec (tubeLogPosition x):=by
    rw [mk];exact (tube_shell_parametrization c sc U ort det ω spin).2 x
  have transported:=polar_transport_match c.material c.spatial q (sc ▸ c.source_zero) cd (placed f.chart) f.chart.base.coords t loc
  rw [pos] at transported
  rw [g.mark,pose]
  filter_upwards [(Cartesian.linear U).continuous.continuousAt.eventually transported] with y h
  let F:=polarTransport c.material c.spatial q t (placed f.chart)
  change fderiv ℝ (F ∘ (Cartesian.linear U)) y _=_
  rw [(h.1.hasFDerivAt.comp y (Cartesian.linear U).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact (congrArg (fderiv ℝ _ (U.mulVec y)) (polar_ruler_generator_field _ U ort y)).trans h.2

end
end Ericksen.Plane.Dilation
