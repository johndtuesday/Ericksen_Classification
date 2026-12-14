import Ericksen.PhysicalPolarCap
import Ericksen.SectionCircleReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm KillingFlow

/-- Rotation by the flow of a skew generator commutes with that generator.
This identifies the actual Cartesian axis after undoing the logarithmic rotation. -/
theorem rotation_commutes_spin (g : Generator 0) (t : ℝ) (v : V) :
    g.rotation (linearPart g t v)=linearPart g t (g.rotation v) := by
  have a:=rotate_time g 0 (linearPart g t v)
  have b:=(linearPart g t).hasFDerivAt.comp_hasDerivAt 0 (rotate_time g 0 v)
  have eq (s : ℝ) : linearPart g s (linearPart g t v)=linearPart g t (linearPart g s v) := by
    rw [←rotation_add,add_comm,rotation_add]
  simpa only [rotation_zero] using a.unique (b.congr_of_eventuallyEq (Eventually.of_forall eq))

/-- A centered target displacement on the physical axis gives a quotient
direction on that same axis, for the actual generator and arbitrary radius. -/
theorem corotating_axis_of_physical_axis (D : Generator 1) (p x : V) (zero : D.rotation (x-p)=0) :
    D.rotation (corotatingDirection D p x)=0 := by
  let g:=sphereRotation 0 D.spin
  have rot (w : V) : g.rotation w=D.rotation w := by
    rw [g.rotation_eq_cross,D.rotation_eq_cross];change crossProduct (KillingData.generator _).spin w=_
    rw [killingData_spin]
  unfold corotatingDirection
  rw [←rot,rotation_commutes_spin,rot]
  change linearPart g _ (D.rotation (_⁻¹ • (x-p)))=0
  rw [map_smul,zero,smul_zero,map_zero]

/-- Near an off-axis opposite trace, all actual centered images belong to
one compact subset of the complement of the opposite rotation axis. -/
theorem compact_band_at_opposite_trace (D : Generator 1) (p T : V) (off : D.rotation T≠0)
    (A : Set V) (cp : IsCompact A) (avoid : p∉A) :
    ∃ η>0,∃ K : Set V,IsCompact K ∧ (∀ v∈K,D.rotation v≠0) ∧
      ∀ x∈A,dist (corotatingDirection D p x) T≤η → x-p∈K := by
  obtain ⟨η,ph,ballIn⟩:=Metric.mem_nhds_iff.mp ((isOpen_ne_fun D.rotation.continuous continuous_const).mem_nhds off)
  letI : CompactSpace A:=isCompact_iff_compactSpace.mp cp
  have ct : Continuous (fun x : A=>corotatingDirection D p x.val) :=
    continuous_iff_continuousAt.mpr fun x=>((corotating_direction_regular D p x.val
      (fun e=>avoid (e ▸ x.property))).2.continuousAt.comp continuous_subtype_val.continuousAt)
  let L : Set A:=(fun x : A=>corotatingDirection D p x.val) ⁻¹' closedBall T (η/2)
  have comp : IsCompact L:=(isClosed_closedBall.preimage ct).isCompact
  refine ⟨η/2,half_pos ph,(fun y : A=>y.val-p) '' L,comp.image (continuous_subtype_val.sub continuous_const),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ bad
    have distLe : dist (corotatingDirection D p x.val) T≤η/2:=hx
    exact ballIn (mem_ball.mpr (distLe.trans_lt (half_lt_self ph))) (corotating_axis_of_physical_axis D p x.val bad)
  · intro x hx close;exact ⟨⟨x,hx⟩,close,rfl⟩

/-- At every lifted label, evaluation of the section is the physical
image of each actual representative of its ambient germ. -/
theorem polar_section_representative {d} (c : MaterialCircleBand) (U : Mat) (r : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r) (z : shellStrip) :
    ∃ h : BasedFrame d,h.chart.base.coords=materialShellMark c.sourceCenter U r z ∧ h.point=G z ∧
      materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
      (∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (c.material.field y)=c.spatial.field (placed h.chart y)) ∧
      S z∈graph (placed h.chart) univ := by
  obtain ⟨h,b,sl,law,gr⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
  have val:=(read z _ gr).self_of_nhds
  exact ⟨h,b,(congrArg (placed h.chart) b).trans val.symm,sl,law,gr⟩

end
end Ericksen.Plane.Dilation
