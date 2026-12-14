import Ericksen.MixedProfileDevelopment
import Ericksen.LiftedMixedExclusion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The physical profile respects the full forward germ at the marked
point. This transfers a whole-cover witness between local representatives. -/
theorem mixed_lift_of_placement_germ {F H : V → V} (p q : V) (U : Mat) (r ω K : ℝ)
    (b : shellStrip) (same : F =ᶠ[𝓝 (materialShellMark q U r b)] H)
    (lifted : hasMixedShellLift (fun y=>dot (F y-p) (F y-p)) q U r ω K b.val.1 b.val.2) :
    hasMixedShellLift (fun y=>dot (H y-p) (H y-p)) q U r ω K b.val.1 b.val.2 := by
  obtain ⟨a,C,sol,sm,ag⟩:=lifted
  refine ⟨a,C,sol,sm,EventuallyEq.trans ?_ ag⟩
  have ct : Continuous (fun z : ℝ × ℝ=>shellPoint q U r z.1 z.2) := by
    have row : Continuous (fun z : ℝ × ℝ=>polarDirections z.1 z.2 0) := by
      apply continuous_pi;intro i;fin_cases i <;> simp [polarDirections] <;> fun_prop
    exact continuous_const.add (((Cartesian.linear U).continuous.comp row).const_smul r)
  exact (ct.continuousAt (x:=b.val) |>.tendsto.eventually same).mono
    fun z eq=>congrArg (fun w : V=>(r^2)⁻¹*dot (w-p) (w-p)) eq.symm

/-- On a physical neighborhood every moving material point has the bounded
mixed shell in some aligned ruler. The original mark itself may lie on the
axis. All these representatives have the original common force readings. -/
theorem physical_mixed_cover_near {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (q p : V) (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    mixedCoverAtMovingPoints (placed f.chart) Y q p f.chart.base.coords := by
  let sl:=materialSlopePair f Y D
  let c : MaterialCircleBand :=
    { material:=Y,spatial:=D,sourceCenter:=q,source_zero:=cen
      band:=∅,compact_band:=isCompact_empty,off_axis:=by simp,accelerationBound:=0,forwardSlope:=sl.1,inverseSlope:=sl.2 }
  have seed : materialRealizedAt d c (placed f.chart) f.chart.base.coords := ⟨f,rfl,EventuallyEq.rfl,rfl,push⟩
  filter_upwards [material_seed_neighborhood pos inj seed] with y here
  intro off
  have axis : Y.rotation (y-q)≠0 := by simpa only [sphere_rotation_field,Y.rotation_eq_cross] using off
  obtain ⟨U,r,ω,b,ort,proper,spin,pω,pr,hit⟩:=off_axis_material_label Y q y axis
  obtain ⟨h,m,germ,_,law⟩:=here
  have localPush : ∀ᶠ z in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) z (Y.field z)=D.field (placed h.chart z) := m.symm ▸ law
  have lifted:=material_mixed_shell_from_germ pos inj h Y D q p U r ω b cen dp pure ort proper spin pω.ne' pr (m.trans hit) localPush
  exact ⟨U,r,ω,b.val.1,b.val.2,_,ort,proper,spin,pr,pω.ne',b.property.1,hit,
    mixed_lift_of_placement_germ p q U r ω _ b (hit ▸ germ) lifted⟩

/-- For a pure spatial dilation the physical squared radius is axisymmetric
on the original material germ, before any dimension-bound assumption. -/
theorem forward_physical_mixed_axial {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (Y D : Generator 1) (q p : V) (cen : Y.field q=0) (dp : D.field p=0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0 :=
  mixed_cover_gives_axial Y q p _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide))
    (physical_mixed_cover_near pos inj f Y D q p cen dp pure push)

/-- For a pure material dilation, reciprocal equilibrium gives the spatial
version of the same axial first integral at the original mark. The reciprocal
spectrum is determined by the physical chart. -/
theorem inverse_physical_mixed_axial {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (p q : V) (dp : D.field p=0) (cen : Y.field q=0) (pure : D.spin=0)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∀ᶠ y in 𝓝 f.point,fderiv ℝ (fun z=>dot (inverseCoord f.chart z-p) (inverseCoord f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0 := by
  have j : Function.Injective (fun i=>(d i)⁻¹) := fun _ _ h=>inj (inv_injective h)
  obtain ⟨g,ch⟩:=basedFrame_of_chart _ (reciprocal_equilibrium f pos) _ j (reciprocal_spectral_germ f pos)
  have mp : ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (Y.field x)=D.field (placed g.chart x) := by
    rw [ch];exact inverse_proper_match f.chart D Y push
  have axial:=forward_physical_mixed_axial g (fun i=>inv_pos.mpr (pos i)) j Y D q p cen dp pure mp
  rw [ch] at axial
  exact axial

/-- The mixed rotation/dilation pair is classified in either orientation at
the original chart: a marked cylinder exists and all three principal twists
vanish on a neighborhood. The dimension bound is only required at d. -/
theorem physical_mixed_exclusion {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (bound : DimensionBound d) (Y D : Generator 1)
    (mixed : (Y.spin≠0 ∧ D.spin=0) ∨ (Y.spin=0 ∧ D.spin≠0))
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    Nonempty (MarkedCylinder f.chart) ∧ ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 := by
  obtain ⟨q,cq,_⟩:=Y.unique_center one_ne_zero
  obtain ⟨p,cp,_⟩:=D.unique_center one_ne_zero
  rcases mixed with ⟨rot,pure⟩|⟨pure,rot⟩
  · exact forward_mixed_axial_classification f pos inj bound Y D q p cq cp rot pure push
      (forward_physical_mixed_axial f pos inj Y D q p cq cp pure push)
  · exact inverse_mixed_axial_classification f pos inj bound Y D q p cq cp pure rot push
      (inverse_physical_mixed_axial f pos inj Y D q p cq cp pure push)

end
end Ericksen.Plane.Dilation
