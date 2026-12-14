import Ericksen.MixedRotationAtEveryMark
import Ericksen.ReciprocalEquilibrium
import Ericksen.MarkedKillingClassification

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- With pure spatial dilation, scalar axial symmetry on the physical germ
develops its specified material spin into a common Killing field at any mark. -/
theorem forward_mixed_axial_match {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (Y D : Generator 1) (q p : V) (cen : Y.field q=0) (dp : D.field p=0) (spin : Y.spin≠0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (ax : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∃ Z : Generator 0,forwardMatch f (sphereRotation q Y.spin) Z := by
  apply mixed_axial_development f pos Y p q cen spin _ ax
  exact push.mono fun y e=>e.trans (by simp [proper_centered_velocity D p _ dp,D.rotation_eq_cross,pure])

/-- With pure material dilation the same reconstruction takes place in the
actual inverse placement. Returning through its derivative gives a common
field on the original chart with the specified spatial spin. -/
theorem inverse_mixed_axial_match {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (p q : V) (dp : D.field p=0) (cen : Y.field q=0) (pure : D.spin=0) (spin : Y.spin≠0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (ax : ∀ᶠ y in 𝓝 f.point,fderiv ℝ (fun z=>dot (inverseCoord f.chart z-p) (inverseCoord f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∃ Z : Generator 0,forwardMatch f Z (sphereRotation q Y.spin) := by
  obtain ⟨h,ch⟩:=basedFrame_of_chart _ (reciprocal_equilibrium f pos) _ (fun _ _ eq=>inj (inv_injective eq)) (reciprocal_spectral_germ f pos)
  obtain ⟨p',_,cp,_,eu⟩:=inverse_mixed_euler f.chart D Y pure push
  obtain ⟨_,_,unique,_⟩:=D.unique_center one_ne_zero
  have pe:p'=p:=(unique _ cp).trans (unique _ dp).symm
  subst p'
  have law : ∀ᶠ z in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) z (Y.field z)=placed h.chart z-p:=by rw [ch];exact eu
  obtain ⟨Z,match_⟩:=mixed_axial_development h (fun i=>inv_pos.mpr (pos i)) Y p q cen spin law (by rw [ch];exact ax)
  have back:=inverse_push_germ h.chart (sphereRotation q Y.spin) Z match_
  rw [ch,(reciprocal_mark_volume f.chart f.inc.1).1] at back
  exact ⟨Z,back⟩

/-- In the rotating-material orientation, a locally axisymmetric squared
radius gives the marked cylinder and all three zero spatial twists locally
under the fixed-spectrum dimension bound. -/
theorem forward_mixed_axial_classification {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (Y D : Generator 1) (q p : V)
    (cen : Y.field q=0) (dp : D.field p=0) (spin : Y.spin≠0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (ax : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  obtain ⟨Z,m⟩:=forward_mixed_axial_match f pos Y D q p cen dp spin pure push ax
  apply marked_angular_killing_classification f pos inj bound _ Z _ m
  simpa only [sphereRotation,killingData_spin] using spin

/-- In the rotating-spatial orientation, the reconstructed material spin
is nonzero at positive simple spectrum. The original chart admits a marked
cylinder and its three spatial twists vanish on a neighborhood. -/
theorem inverse_mixed_axial_classification {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (D Y : Generator 1) (p q : V)
    (dp : D.field p=0) (cen : Y.field q=0) (pure : D.spin=0) (spin : Y.spin≠0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (ax : ∀ᶠ y in 𝓝 f.point,fderiv ℝ (fun z=>dot (inverseCoord f.chart z-p) (inverseCoord f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  obtain ⟨Z,m⟩:=inverse_mixed_axial_match f pos inj D Y p q dp cen pure spin push ax
  have ns : (sphereRotation q Y.spin).spin≠0:=by simpa only [sphereRotation,killingData_spin] using spin
  exact marked_angular_killing_classification f pos inj bound Z _ (fun z=>ns ((matched_spin_zero_iff f pos inj _ _ m).mp z)) m

end
end Ericksen.Plane.Dilation
