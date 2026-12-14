import Ericksen.MixedAxialClassification

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At a moving point, the original squared radius admits a bounded
whole-cover solution agreeing with its shell in a proper spin-aligned
ruler. The witnesses include a positive radius and an interior latitude.
This predicate imposes no chart conditions at fixed points of the rotation. -/
def mixedCoverAtMovingPoints (G : V → V) (Y : Generator 1) (q p x : V) : Prop :=
  ∀ᶠ y in 𝓝 x,(sphereRotation q Y.spin).field y≠0 →
    ∃ (U : Mat) (r ω s t K : ℝ),U.transpose*U=1 ∧ U.det=1 ∧
      Y.spin=ω • U.mulVec (basisVector 2) ∧ 0<r ∧ ω≠0 ∧ s∈Ioo 0 Real.pi ∧
      y=shellPoint q U r s t ∧ hasMixedShellLift (fun z=>dot (G z-p) (G z-p)) q U r ω K s t

/-- Whole-cover realizations at nearby moving points imply the physical
axial first integral throughout the germ. Stationary points require no
spherical chart, and the signed frequency may vary between witnesses. -/
theorem mixed_cover_gives_axial {G : V → V} (Y : Generator 1) (q p x : V)
    (reg : ContDiffAt ℝ 2 G x) (cover : mixedCoverAtMovingPoints G Y q p x) :
    ∀ᶠ y in 𝓝 x,fderiv ℝ (fun z=>dot (G z-p) (G z-p)) y ((sphereRotation q Y.spin).field y)=0 := by
  filter_upwards [reg.eventually (by norm_num),cover] with y sm ex
  by_cases zero : (sphereRotation q Y.spin).field y=0
  · rw [zero,map_zero]
  obtain ⟨U,r,ω,s,t,K,ort,det,spin,pr,nw,hs,point,lifted⟩:=ex zero
  subst y
  simpa only [sphere_rotation_field,Y.rotation_eq_cross] using
    mixed_shell_lift_spin_zero (fun z=>dot (G z-p) (G z-p)) Y q U r ω K s t ort det spin pr.ne' nw hs
      (squared_radius_regular G _ p sm) lifted

/-- Continued whole-cover data for the material rotating ruler of a mixed
pair give the marked cylinder and all three zero spatial twists on the
original chart under the fixed-spectrum dimension bound. -/
theorem forward_mixed_cover_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (Y D : Generator 1) (q p : V)
    (cen : Y.field q=0) (dp : D.field p=0) (spin : Y.spin≠0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (cover : mixedCoverAtMovingPoints (placed f.chart) Y q p f.chart.base.coords) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  apply forward_mixed_axial_classification f pos inj bound Y D q p cen dp spin pure push
  exact mixed_cover_gives_axial Y q p _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)) cover

/-- Continued whole-cover data for the spatial rotating ruler, with the
actual inverse placement, give the same marked-cylinder and zero-twist
conclusion on the original chart. The dimension bound is taken at d. -/
theorem inverse_mixed_cover_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (D Y : Generator 1) (p q : V)
    (dp : D.field p=0) (cen : Y.field q=0) (pure : D.spin=0) (spin : Y.spin≠0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (cover : mixedCoverAtMovingPoints (inverseCoord f.chart) Y q p f.point) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  apply inverse_mixed_axial_classification f pos inj bound D Y p q dp cen pure spin push
  exact mixed_cover_gives_axial Y q p _ ((f.chart.smoothInverse.contDiffAt
    (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (by decide)) cover

end
end Ericksen.Plane.Dilation
