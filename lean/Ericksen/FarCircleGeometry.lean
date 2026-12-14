import Ericksen.OuterScrewVelocities
import Ericksen.MovingMeridianBand
import Ericksen.AngularCircleBound

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix

/-- Keep a fixed circle radius and radial annulus in normalized coordinates.
Push the original screws and axis point forward by the physical length r. -/
def farCircle (c : CircleGeometry) (r : ℝ) (pr : 0<r) : CircleGeometry where
  source:=scaledScrew c.source r
  target:=scaledScrew c.target r
  axisPoint:=r⁻¹ • c.axisPoint
  spin:=c.spin
  axis:=by
    rw [scaledScrew_field _ pr.ne',smul_inv_smul₀ pr.ne']
    change c.target.rotation (r⁻¹ • c.target.field c.axisPoint)=0
    rw [map_smul,c.axis,smul_zero]
  minRadius:=c.minRadius
  maxRadius:=c.maxRadius
  minRadius_pos:=c.minRadius_pos
  order:=c.order
  radius:=c.radius
  radius_pos:=c.radius_pos
  forwardSlope:=c.forwardSlope
  inverseSlope:=c.inverseSlope

/-- An actual physical witness in each normalized annulus gives a moving
target band about the dilated axis points. No convergence of the axial
positions of those witnesses is required. -/
def far_circle_band {d : V} (c : CircleGeometry) {r : ℕ → ℝ} (pr : ∀ n,0<r n) (far : Tendsto r atTop atTop)
    (g : ℕ → BasedFrame d) (ok : ∀ n,(farCircle c (r n) (pr n)).Realized (g n)) :
    MovingRadialBand (farMotion c.target r far) (fun n=>(g n).point) where
  center n:=(r n)⁻¹ • c.axisPoint
  shrinks:=by simpa using (tendsto_inv_atTop_zero.comp far).smul (tendsto_const_nhds (x:=c.axisPoint))
  centered:={
    center:=0
    spin_ne:=c.spin
    on_axis:=by simp [farMotion,Generator.field]
    inner:=c.minRadius
    outer:=c.maxRadius
    positive:=c.minRadius_pos
    radii:=Eventually.of_forall (fun n=>by
      simpa only [orbitRadiusSq,sub_zero] using (ok n).radial)
    ordered:=c.order }
  origin:=rfl

/-- Compactness of the actual material and spatial velocities on a fixed
normalized annulus, with nonzero limiting transverse acceleration in the
material body. Both pitches and arbitrary axial labels are allowed. -/
theorem far_circle_velocity_limits {d : V} (pos : ∀ i,0<d i) (c : CircleGeometry) (ss : c.source.spin≠0)
    {r : ℕ → ℝ} (pr : ∀ n,0<r n) (far : Tendsto r atTop atTop) (g : ℕ → BasedFrame d)
    (ok : ∀ n,(farCircle c (r n) (pr n)).Realized (g n)) :
    let s:=farMotion c.source r far
    let t:=farMotion c.target r far
    ∃ (φ : ℕ → ℕ) (u v : V),StrictMono φ ∧ u≠0 ∧ v≠0 ∧ c.source.rotation u≠0 ∧
      Tendsto (fun n=>(s.motion (φ n)).field (inverseCoord (g (φ n)).chart (g (φ n)).point)) atTop (𝓝 u) ∧
      Tendsto (fun n=>(t.motion (φ n)).field (g (φ n)).point) atTop (𝓝 v) := by
  let s:=farMotion c.source r far
  let t:=farMotion c.target r far
  let band:=far_circle_band c pr far g ok
  let Y n:=t.nominal.field ((g n).point-band.center n)
  obtain ⟨a,b,pa,range⟩:=angular_band_speed_bounds t.nominal band.centered.center band.centered.spin_ne
    band.centered.on_axis _ _ band.centered.positive band.centered.ordered
  have yr : ∀ᶠ n in atTop,‖Y n‖∈Icc a b:=band.centered.radii.mono (fun n hn=>range _ hn)
  let K:=closedBall (0:V) b ∩ {x:V | a≤‖x‖}
  have ck : IsCompact K:=(isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨v,hv,ψ,mono,lim⟩:=ck.tendsto_subseq' (x:=Y)
    (yr.mono (fun n h=>⟨mem_closedBall_zero_iff.mpr h.2,h.1⟩)).frequently
  have vn : v≠0:=norm_pos_iff.mp (pa.trans_le hv.2)
  have cor : Tendsto (fun n=>c.target.rotation (band.center n)+t.offset n) atTop (𝓝 0):=by
    simpa only [map_zero,zero_add,Function.comp_def] using
      (c.target.rotation.continuous.continuousAt.tendsto.comp band.shrinks).add t.vanishing
  let B n:=(t.motion n).field (g n).point
  have bcv : Tendsto (B ∘ ψ) atTop (𝓝 v):=by
    have eq n : B n=Y n+(c.target.rotation (band.center n)+t.offset n):=by
      simp only [B,Y,MovingMotion.motion,Generator.field,zero_smul,zero_add,farMotion,t,map_sub,add_zero]; abel
    simpa only [Function.comp_def,eq,add_zero] using lim.add (cor.comp mono.tendsto_atTop)
  let A n:=(s.motion n).field (inverseCoord (g n).chart (g n).point)
  obtain ⟨k,pk,spectral⟩:=spectral_speed_bounds d pos
  have speed n : ‖B n‖≤k*‖A n‖ ∧ ‖A n‖≤k*‖B n‖:=by
    let f:=g n
    let x:=inverseCoord f.chart f.point
    have base : x=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    have trans : (gradient f.chart.place x).mulVec (A n)=B n:=by
      change (jac (placed f.chart) x).mulVec ((s.motion n).field x)=(t.motion n).field f.point
      rw [mat_action,base]; simpa only [s,t,farMotion_at] using (ok n).push.self_of_nhds
    have spec:=f.frame.self_of_nhds
    obtain ⟨hi,lo⟩:=spectral (gradient f.chart.place x) (f.axes f.point) spec.2.1 spec.2.2.1 (A n)
    rw [trans] at hi lo; exact ⟨hi,lo⟩
  have ev : ∀ᶠ n in atTop,A (ψ n)∈closedBall (0:V) (k*(‖v‖+1)):=by
    filter_upwards [bcv.norm.eventually (gt_mem_nhds (show ‖v‖<‖v‖+1 by linarith))] with n hn
    exact mem_closedBall_zero_iff.mpr ((speed _).2.trans (mul_le_mul_of_nonneg_left hn.le pk.le))
  obtain ⟨u,_,χ,inc,uc⟩:=(isCompact_closedBall ..).tendsto_subseq' ev.frequently
  let φ:=ψ ∘ χ
  have vc : Tendsto (B ∘ φ) atTop (𝓝 v):=bcv.comp inc.tendsto_atTop
  have lower : ‖v‖≤k*‖u‖:=le_of_tendsto_of_tendsto vc.norm (uc.norm.const_mul k) (Eventually.of_forall fun n=>(speed (φ n)).1)
  have un : u≠0:=by intro h; rw [h,norm_zero,mul_zero] at lower; exact (not_le_of_gt (norm_pos_iff.mpr vn)) lower
  have vel n : (radiusGenerator c.source (r n • inverseCoord (g n).chart (g n).point) (r n)).translation=A n:=by
    change _=(s.motion n).field _
    rw [show s.motion n=scaledScrew c.source (r n) from farMotion_at ..,scaledScrew_field _ (pr n).ne']; rfl
  have perp:=normalized_pitch_limit c.source (fun n=>r (φ n) • inverseCoord (g (φ n)).chart (g (φ n)).point)
    (far.comp (mono.comp inc).tendsto_atTop) (v:=u) (uc.congr fun n=>(vel (φ n)).symm)
  have positive (x:V) (nx:x≠0) : 0<dot x x:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun h=>nx (dotProduct_self_eq_zero.mp h.symm))
  refine ⟨φ,u,v,mono.comp inc,un,vn,?_,uc,vc⟩
  intro h
  have eq:=rotation_square c.source u
  rw [h,perp] at eq
  have contradiction : 0=dot c.source.spin c.source.spin*dot u u:=by simpa [dot] using eq
  exact (mul_pos (positive _ ss) (positive _ un)).ne contradiction

end
end Ericksen.Plane.ScrewExterior
