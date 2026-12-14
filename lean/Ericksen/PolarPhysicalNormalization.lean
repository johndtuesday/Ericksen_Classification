import Ericksen.PolarMarkedTwistReturn
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A unit-rate generator in coordinates based at its center. -/
def poleCenteredMotion (D : Generator 1) : Generator 1 := ⟨0,D.rotation,D.skew⟩

/-- Centering both origins preserves the actual differential matching law on an open germ. -/
theorem pole_shift_match {d : V} (f : BasedFrame d) (D Y : Generator 1) (a b : V)
    (cd : D.field a=0) (cy : Y.field b=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=Y.field (placed f.chart x)) :
    let g:=shiftedFrame f a b
    ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y ((poleCenteredMotion D).field y)=(poleCenteredMotion Y).field (placed g.chart y) := by
  intro g
  have base : g.chart.base.coords+a=f.chart.base.coords:=sub_add_cancel ..
  have read (P : Generator 1) (c : V) (hc : P.field c=0) (z : V) :
      P.field (z+c)=(poleCenteredMotion P).field z:=by
    rw [proper_centered_velocity P c _ hc,add_sub_cancel_right];simp [poleCenteredMotion,Generator.field]
  have cv:=(continuous_id.add (continuous_const (y:=a))).tendsto' _ _ base
  filter_upwards [cv.eventually law] with x hx
  change fderiv ℝ (shiftPlacement a b (placed f.chart)) x _=(poleCenteredMotion Y).field (placed f.chart (x+a)-b)
  rw [shift_placement_derivative,←read D a cd,←read Y b cy,sub_add_cancel];exact hx

/-- The cyclic Frobenius coefficient is unchanged by independent changes of origin. -/
theorem pole_shift_twist {d : V} (f : BasedFrame d) (a b : V) (j : Fin 3) :
    principalTwist (shiftedFrame f a b).axes j (shiftedFrame f a b).point=principalTwist f.axes j f.point := by
  let y:=(shiftedFrame f a b).point
  have back : y+b=f.point:=by simp [y,shifted_frame_point]
  change dot (principalColumn f.axes j (y+b)) (bracket (fun z=>principalColumn f.axes _ (z+b)) (fun z=>principalColumn f.axes _ (z+b)) y)=_
  simp only [bracket,fderiv_comp_add_right,back];rfl

/-- The signed twist in the rescaled physical frame is the radius times its original value. -/
theorem pole_scale_twist {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0) (j : Fin 3) :
    principalTwist (dilationFrame f r hr).axes j (dilationFrame f r hr).point=r*principalTwist f.axes j f.point := by
  let y:=(dilationFrame f r hr).point
  have back : r • y=f.point:=by rw [show y=r⁻¹ • f.point from dilationFrame_point f hr,smul_inv_smul₀ hr]
  have der (F : V→V) (z v : V) : fderiv ℝ (fun x=>F (r • x)) z v=r • fderiv ℝ F (r • z) v:=by
    let L:=dilationEquiv (n:=3) r hr
    change fderiv ℝ (F ∘ L) z v=_
    rw [L.comp_right_fderiv];exact map_smul (fderiv ℝ F (r • z)) r v
  change dot (principalColumn f.axes j (r • y)) (bracket (fun z=>principalColumn f.axes _ (r • z)) (fun z=>principalColumn f.axes _ (r • z)) y)=_
  simp only [bracket,der,back,←smul_sub];exact dotProduct_smul ..

/-- Changing length units preserves the matching law for centered proper motions. -/
theorem pole_scale_match {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0) (D Y : Generator 1)
    (cd : D.field 0=0) (cy : Y.field 0=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=Y.field (placed f.chart x)) :
    let g:=dilationFrame f r hr
    ∀ᶠ y in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) y (D.field y)=Y.field (placed g.chart y) := by
  intro g
  have cv : Tendsto (fun x:V=>r • x) (𝓝 g.chart.base.coords) (𝓝 f.chart.base.coords):=by
    exact (continuous_const.smul continuous_id : Continuous (fun x:V=>r • x)).tendsto' _ _ (smul_inv_smul₀ hr _)
  have hom (P : Generator 1) (cen : P.field 0=0) (s : ℝ) (z : V) : P.field (s • z)=s • P.field z:=by
    simp only [proper_center_increment P 0 _ cen,sub_zero,map_smul]
  filter_upwards [cv.eventually law] with x hx
  change fderiv ℝ (dilationConjugate r (placed f.chart)) x _=Y.field (r⁻¹ • placed f.chart (r • x))
  rw [dilation_conjugate_derivative r hr,hom Y cy,←hx,hom D cd,map_smul,inv_smul_smul₀ hr]

/-- At any nonaxial spatial point, recentering and rescaling return the normalized
exclusion to the actual physical mark at its original length scale. -/
theorem pole_off_axis_exclusion {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (D Y : Generator 1) (a b : V) (cd : D.field a=0) (cy : Y.field b=0) (f : BasedFrame d)
    (off : Y.rotation (f.point-b)≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∃ j,principalTwist f.axes j f.point=0 := by
  let g:=shiftedFrame f a b
  have goff : Y.rotation g.point≠0:=by simpa [g,shifted_frame_point] using off
  have nz : g.point≠0:=fun h=>goff (by rw [h,map_zero])
  obtain ⟨pr,unit⟩:=radial_projection_unit nz
  let r:=normRadius g.point
  let h:=dilationFrame g r pr.ne'
  have at0 (P : Generator 1) : (poleCenteredMotion P).field 0=0:=by simp [poleCenteredMotion,Generator.field]
  obtain ⟨j,zero⟩:=normalized_rotating_mark_exclusion pos inj (poleCenteredMotion D) (poleCenteredMotion Y) 0
    (at0 D) (at0 Y) h (by simpa [h,dilationFrame_point,r] using unit)
    (by change Y.rotation h.point≠0;rw [show h.point=r⁻¹ • g.point from dilationFrame_point ..,map_smul];exact smul_ne_zero (inv_ne_zero pr.ne') goff)
    (pole_scale_match g pr.ne' _ _ (at0 D) (at0 Y) (pole_shift_match f D Y a b cd cy law))
  rw [show principalTwist h.axes j h.point=r*principalTwist g.axes j g.point from pole_scale_twist ..,
    show principalTwist g.axes j g.point=principalTwist f.axes j f.point from pole_shift_twist ..] at zero
  exact ⟨j,(mul_eq_zero.mp zero).resolve_left pr.ne'⟩
end
end Ericksen.Plane.Dilation
