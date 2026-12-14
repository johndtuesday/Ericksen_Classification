import Ericksen.PhysicalScrewCylinderLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior

/-- Within any prescribed material neighborhood, the original chart can be
rebased off the target axis with the same placement, signed axes, generators
and both pressure readings. -/
theorem matched_angular_rebase_within {d : V} (f : BasedFrame d) (s t : Generator 0)
    (push : forwardMatch f s t) (nt : t.spin≠0) (q : V)
    (U : Set V) (near : U∈𝓝 f.chart.base.coords) :
    ∃ (x : V) (hx : x∈f.chart.source) (h : BasedFrame d),x∈U ∧ h.chart=f.chart.rebase x hx ∧ h.axes=f.axes ∧
      forwardMatch h s t ∧ foot t.spin (h.point-q)≠0 ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point := by
  classical
  let c := f.chart
  have tgt := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have mark : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have cv : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←mark]; exact (c.smoothInverse.contDiffAt tgt).continuousAt.tendsto
  obtain ⟨plus,minus⟩ := slopes_on_rebase f s t push
  by_contra absent
  have van : (fun y => foot t.spin (y-q))=ᶠ[𝓝 f.point] fun _ => 0 := by
    filter_upwards [cv.eventually (based_meridian_rebase f),cv.eventually (eventually_eventually_nhds.mpr push),
      cv.eventually plus,minus,tgt,cv.eventually near] with y avail motion first second belongs inU
    obtain ⟨hx,h,chart,axes⟩ := avail
    have hp : h.point=y := by rw [BasedFrame.point,chart];exact congrArg Current.coords (c.rightInv _ belongs)
    by_contra off
    apply absent
    refine ⟨_,hx,h,inU,chart,axes,?_,hp ▸ off,?_,?_⟩
    · rw [forwardMatch,chart]; exact motion
    · rw [chart]; exact first
    · rw [hp,chart]; exact second
  have deriv : HasFDerivAt (fun y => foot t.spin (y-q)) (foot t.spin) f.point := by
    change HasFDerivAt ((foot t.spin) ∘ fun y : V => y-q) _ f.point
    simpa using (foot t.spin).hasFDerivAt.comp f.point ((hasFDerivAt_id f.point).sub_const q)
  have zero : foot t.spin=0 := (deriv.congr_of_eventuallyEq van.symm).unique (hasFDerivAt_const 0 f.point)
  have no (v : V) : t.rotation v=0 := by
    have eq : v=height t.spin v • t.spin := sub_eq_zero.mp (show foot t.spin v=0 by rw [zero];rfl)
    conv_lhs => rw [eq,map_smul,t.rotation_eq_cross,cross_self,smul_zero]
  exact nt (by simp [Generator.spin,no])

/-- Even if the given spatial mark lies on the screw axis, a nearby mark
on the very same physical chart lies off that axis and retains the two
given force slopes and the original matched generators. -/
theorem matched_angular_rebase_pressures {d : V} (f : BasedFrame d) (s t : Generator 0)
    (push : forwardMatch f s t) (nt : t.spin≠0) (q : V) :
    ∃ h : BasedFrame d,forwardMatch h s t ∧ foot t.spin (h.point-q)≠0 ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point := by
  obtain ⟨_,_,h,_,_,_,motion,off,first,second⟩ :=
    matched_angular_rebase_within f s t push nt q Set.univ Filter.univ_mem
  exact ⟨h,motion,off,first,second⟩

/-- Any local doubly angular pair at positive simple spectrum has a
physical pure-rotation blow-down with its own forward and inverse
pressure readings. No initial radius, global continuation, boundedness,
axis avoidance, nonzero pressure or dimension assumption is needed. -/
theorem local_angular_blowdown {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t) :
    Nonempty (AngularBlowdown d s t (forceSlope (placed f.chart) s f.chart.base.coords)
      (forceSlope (inverseCoord f.chart) t f.point)) := by
  have nt := (matched_spin_zero_iff f pos inj s t push).not.mp ns
  obtain ⟨q,axis,_,_⟩ := angular_speed_profile t nt
  obtain ⟨g,law,off,plus,minus⟩ := matched_angular_rebase_pressures f s t push nt q
  obtain ⟨m⟩ := physical_meridian_exists t q g.point nt off
  rw [←plus,←minus]; exact based_angular_blowdown g pos inj s t ns nt law axis m

/-- All escaping limits constructed here are marked regular logarithmic
cylinders if the local pure-rotation classification holds at this spectrum. -/
theorem local_angular_cylinder_tangent {d : V}
    (classified : ∀ m : RotationMark d,Nonempty (MarkedCylinder m.frame.chart))
    (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (push : forwardMatch f s t) :
    ∃ b : AngularBlowdown d s t (forceSlope (placed f.chart) s f.chart.base.coords)
      (forceSlope (inverseCoord f.chart) t f.point),Nonempty (MarkedCylinder b.mark.frame.chart) := by
  obtain ⟨b⟩ := local_angular_blowdown f pos inj s t ns push
  exact ⟨b,classified b.mark⟩

/-- For local matched angular motions of any pitch, either both measured
pressures vanish or they are oppositely signed with a unique spectral ratio,
under the compatible-state bound. This concerns the original pressures,
including when one of the original marks is on a screw axis. -/
theorem local_angular_pressure_alternative {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0)
    (ns : s.spin≠0) (push : forwardMatch f s t) :
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    (k=0 ∧ l=0) ∨ (k≠0 ∧ k*l<0 ∧ ∃! j,-l/k=d j) := by
  intro k l
  by_cases slope : k≠0 ∨ l≠0
  · obtain ⟨b⟩ := local_angular_blowdown f pos inj s t ns push
    have nz : measuredSlope b.mark := by
      unfold measuredSlope; rw [b.forwardPressure,b.inversePressure]; exact slope
    have res := local_rotation_signed_resonance b.mark nz bound
    exact Or.inr (by simpa only [b.forwardPressure,b.inversePressure] using res)
  · exact Or.inl (by simpa only [not_or,not_not] using slope)

end
end Ericksen.Plane.CylinderModes
