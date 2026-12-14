import Ericksen.PhysicalScrewLongitude

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Local covariance sweeps an arbitrary meridian tensor identity to an open
three-dimensional Cartesian neighborhood in posed polar coordinates. -/
theorem screw_sector_covariance {d : V} (h : BasedFrame d) (s t : Generator 0)
    (ss : s.spin≠0) (motion : forwardMatch h s t) {c x : V} (axis : s.rotation (s.field c)=0)
    (m : PhysicalMeridian s c x) (y : P) (mark : h.chart.base.coords=m.atCoord (y 0) (y 1))
    (T : P → Mat) (sectionLaw : ∀ᶠ q in 𝓝 y,pullMetric (placed h.chart) (m.atCoord (q 0) (q 1))=
      (meridianScrewRuler m).transpose*T q*meridianScrewRuler m) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    ∀ᶠ u in 𝓝 (![y 0,0,y 1]:V),pullMetric (placed h.chart) (g.act (F3.source u))=
      BlockStress.conjugate (g.Q*F3.rotation (u 1)) (T (screwMeridianLabel w (screwSignedPitch s) u)) := by
  intro g w
  let label := screwMeridianLabel w (screwSignedPitch s)
  let time := fun u : V=>u 1/w
  let pair := fun u : V=>(m.atCoord ((label u) 0) ((label u) 1),time u)
  let o : V := ![y 0,0,y 1]
  have ce : Continuous label := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [label,screwMeridianLabel] <;> fun_prop
  have ct : Continuous pair := by unfold pair time PhysicalMeridian.atCoord; fun_prop
  have rec : (![y 0,y 1]:P)=y := by ext i; fin_cases i <;> rfl
  have at0 : label o=y := by simp [label,screwMeridianLabel,o,rec]
  have pair0 : pair o=(h.chart.base.coords,0) := by simp [pair,at0,time,o,mark]
  have near := (ce.tendsto' o y at0).eventually sectionLaw
  have df : ∀ᶠ a in 𝓝 h.chart.base.coords,DifferentiableAt ℝ (placed h.chart) a := by
    filter_upwards [h.chart.openSource.mem_nhds h.chart.hasBase] with a ha
    exact (h.chart.smooth.contDiffAt (h.chart.openSource.mem_nhds ha)).differentiableAt (by simp)
  have cov := (ct.tendsto' o _ pair0).eventually (metric_flow_covariance s t (placed h.chart) (df.and motion))
  filter_upwards [near,cov] with u read transported
  change pullMetric _ (KillingFlow.act s (time u) (m.atCoord ((label u) 0) ((label u) 1)))=
    KillingFlow.rotationMatrix s (time u)*_*_ at transported
  rw [screw_sweep_longitude ss axis m u,read] at transported
  let M := KillingFlow.rotationMatrix s (time u)
  have ang : w*time u=u 1 := by dsimp [time]; field_simp [show w≠0 from (screw_pose_spin ss axis m).1.ne']
  have rot : M*g.Q=g.Q*F3.rotation (u 1) := by
    have eq := screw_pose_rotation ss axis m (time u)
    change M*g.Q=g.Q*F3.rotation (w*time u) at eq; rwa [ang] at eq
  change _=BlockStress.conjugate (g.Q*F3.rotation (u 1)) (T (label u))
  rw [←rot,BlockStress.conjugate,transpose_mul]
  exact transported.trans (by simp [M,g,pair,screwPolarPose,Matrix.mul_assoc])

/-- On any actual representative with the specified measured germ, the band
reads all nine strain entries on its open polar sector with the physical co-moving label. -/
theorem measured_screw_sector_strain {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch h s t) {c x : V} (axis : s.rotation (s.field c)=0)
    (m : PhysicalMeridian s c x) (y : P) (py : 0<y 0) (mark : h.chart.base.coords=m.atCoord (y 0) (y 1))
    {z : ℝ → ℝ → (AugmentedIndex ⊕ Fin 2 → ℝ)}
    (law : (fun a : P=>z (a 1) (a 0)) =ᶠ[𝓝 y] measuredScrewGerm h s t y) :
    let g := screwPolarPose ss axis m
    let w := Real.sqrt (dot s.spin s.spin)
    ∀ᶠ u in 𝓝 (![y 0,0,y 1]:V),pullMetric (placed h.chart) (g.act (F3.source u))=
      BlockStress.conjugate (g.Q*F3.rotation (u 1)) (screwTensorReading d (dot s.spin s.spin) 1
        (z ((screwMeridianLabel w (screwSignedPitch s) u) 1) (u 0))) := by
  apply screw_sector_covariance h s t ss push axis m y mark (fun q=>screwTensorReading d (dot s.spin s.spin) 1 (z (q 1) (q 0)))
  filter_upwards [law,screw_meridian_cartesian_strain h pos inj s t ss push axis m y py mark] with q hz hr
  exact hz ▸ hr

end
end Ericksen.Plane.CylinderModes
