import Ericksen.PlacementMirror
import Ericksen.PhysicalRotationCylinder

namespace Ericksen.Plane
open Set Filter Topology Local Frame Phase Cartesian Matrix
noncomputable section

/-- A spatial or material strain germ admits a reversing Euclidean isometry
fixing this point. The motion may depend on the point. -/
def reversingStrainPoint (T : V → Mat) (x : V) : Prop :=
  ∃ m : Motion, m.act x=x ∧ m.Q.det= -1 ∧
    ∀ᶠ z in 𝓝 x,T (m.act z)=BlockStress.conjugate m.Q (T z)

/-- Density of points with a reversing symmetry suffices on a whole
neighborhood of a smooth simple spectral frame, including extension points. -/
theorem twists_of_dense_reversing_points {d : Vec 3} (inj : Function.Injective d) {A T : V → Mat} {x : V}
    (frame : spectralGerm d T A x) (dense : ∀ᶠ y in 𝓝 x,y∈closure {z | reversingStrainPoint T z}) :
    ∀ᶠ y in 𝓝 x, ∀ i, principalTwist A i y=0 := by
  have frames : ∀ᶠ z in 𝓝 x, spectralGerm d T A z := eventually_eventually_nhds.mpr frame
  obtain ⟨U,hu,op,b⟩ := mem_nhds_iff.mp (frames.and dense)
  let D := {z | reversingStrainPoint T z}
  have cl : U ⊆ closure (U∩D) := fun y hy => op.inter_closure ⟨hy,(hu hy).2⟩
  filter_upwards [op.mem_nhds b] with y hy
  intro i
  have onD : EqOn (principalTwist A i) (fun _ => 0) (U∩D) := by
    intro z hz
    obtain ⟨m,fix,rev,law⟩ := hz.2
    exact twists_zero_of_reversing_motion inj (hu hz.1).1 m fix rev law i
  have ct : ContinuousOn (principalTwist A i) U := fun z hz =>
    (principalTwist_continuousAt ((hu hz).1.self_of_nhds.2.2) i).continuousWithinAt
  exact onD.of_subset_closure ct continuousOn_const inter_subset_left cl hy

/-- For a listed F5 chart, material and spatial strain each have a dense
set of reversing symmetry centers near the respective physical mark. -/
theorem listed_f5_mirror_density {c : Chart} {a m k b R₀ : ℝ} {ha : 0<a} {hR : 0<R₀} {vol : a^2*m*b=1}
    (w : listedFamily c (.logCylinder a m k b R₀ ha hR vol)) :
    (∀ᶠ x in 𝓝 c.base.coords,x∈closure {z | reversingStrainPoint (Meridian.placementGram (placed c)) z}) ∧
    (∀ᶠ y in 𝓝 (placed c c.base.coords),y∈closure {z | reversingStrainPoint (spatialB c) z}) := by
  obtain ⟨g,h,N,T,op,base,sub,_,ot,_,reg,_,image,dense,rows⟩ := w
  let X := g.act ∘ F3.source
  let D := X '' T
  have samples (q : V) (hq : q∈T) :
      reversingStrainPoint (Meridian.placementGram (placed c)) (X q) ∧
      reversingStrainPoint (spatialB c) (placed c (X q)) := by
    have law : placed c ∘ X =ᶠ[𝓝 q] h.act ∘ F5.current a m k b R₀ :=
      Filter.mem_of_superset (ot.mem_nhds hq) fun p hp => rows p hp
    obtain ⟨fm,fs,inter⟩ := f5_paired_height_mirrors g h (reg q hq) a m k b R₀ law
    have hx : X q∈c.source := sub (image ⟨q,hq,rfl⟩)
    exact ⟨⟨_,fm,heightMirror_reverses _ _,material_strain_of_motion_germ c _ _ hx fm inter⟩,
      ⟨_,fs,heightMirror_reverses _ _,strain_of_motion_germ c _ _ hx fm inter⟩⟩
  have mat : D⊆{z | reversingStrainPoint (Meridian.placementGram (placed c)) z} := by
    rintro _ ⟨q,hq,rfl⟩; exact (samples q hq).1
  have spa : placed c '' D⊆{z | reversingStrainPoint (spatialB c) z} := by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩; exact (samples q hq).2
  constructor
  · exact Filter.mem_of_superset (op.mem_nhds base) fun z hz => closure_mono mat (dense hz)
  · have nh : map (placed c) (𝓝 c.base.coords)=𝓝 (placed c c.base.coords) := F3.place_map_nhds c c.hasBase
    rw [←nh,eventually_map]
    filter_upwards [op.mem_nhds base] with x hx
    have ct : ContinuousWithinAt (placed c) D x :=
      (c.smooth.continuousOn.continuousAt (c.openSource.mem_nhds (sub hx))).continuousWithinAt
    exact closure_mono spa (ct.mem_closure_image (dense hx))

/-- Both strain tensors of the logarithmic cylinder have integrable principal
planes wherever the respective simple smooth principal frames are given. -/
theorem listed_f5_two_ruler_twists {c : Chart} {a m k b R₀ : ℝ} {ha : 0<a} {hR : 0<R₀} {vol : a^2*m*b=1}
    (w : listedFamily c (.logCylinder a m k b R₀ ha hR vol))
    {d D : Vec 3} (di : Function.Injective d) (Di : Function.Injective D) {A B : V → Mat}
    (mat : spectralGerm d (Meridian.placementGram (placed c)) A c.base.coords)
    (spa : spectralGerm D (spatialB c) B (placed c c.base.coords)) :
    (∀ᶠ x in 𝓝 c.base.coords,∀ i,principalTwist A i x=0) ∧
    (∀ᶠ y in 𝓝 (placed c c.base.coords),∀ i,principalTwist B i y=0) := by
  obtain ⟨hm,hs⟩ := listed_f5_mirror_density w
  exact ⟨twists_of_dense_reversing_points di mat hm,twists_of_dense_reversing_points Di spa hs⟩

/-- Every smooth based principal frame of a listed logarithmic cylinder
with distinct eigenvalues has vanishing spatial twists on a neighborhood. -/
theorem listed_logCylinder_twists_germ {d : Vec 3} (s : BasedFrame d) (inj : Function.Injective d)
    {a m k b R₀ : ℝ} {ha : 0<a} {hR : 0<R₀} {vol : a^2*m*b=1}
    (w : listedFamily s.chart (.logCylinder a m k b R₀ ha hR vol)) :
    ∀ᶠ y in 𝓝 s.point,∀ i,principalTwist s.axes i y=0 :=
  twists_of_dense_reversing_points inj (s.frame.mono fun _ h => h.2) (listed_f5_mirror_density w).2

theorem listed_logCylinder_twists_at_mark {d : Vec 3} (s : BasedFrame d) (inj : Function.Injective d)
    {a m k b R₀ : ℝ} {ha : 0<a} {hR : 0<R₀} {vol : a^2*m*b=1}
    (w : listedFamily s.chart (.logCylinder a m k b R₀ ha hR vol)) :
    ∀ i,principalTwist s.axes i s.point=0 :=
  (listed_logCylinder_twists_germ s inj w).self_of_nhds

/-- A single nonzero spatial twist excludes dependent speeds on every
open patch of the developed pure-rotation quotient. -/
theorem independent_speeds_of_twist {d : Vec 3} (s : BasedFrame d) (inj : Function.Injective d)
    {q : V} {R Z ψ : P → ℝ} {w v : ℝ}
    (hr : 0 < q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w ≠ 0) (hv : v ≠ 0) (pos : 0 < R (Meridian.radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0 < y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] Meridian.quotientPlacement R Z ψ (v/w) v)
    (twist : ∃ i,principalTwist s.axes i s.point≠0) {x : P} (hx : 0<x 0) :
    ∃ᶠ y in 𝓝 x, Meridian.orbitSpeedJacobian (w^2) (v^2) R y≠0 := by
  apply not_eventually.mp
  intro patch
  obtain ⟨a,b,ha,vol,listed⟩ := Meridian.listed_of_based_rotation_development s hr mark hw hv pos rr rz rp agree hx
    (by simpa only [not_not] using patch)
  obtain ⟨i,hi⟩ := twist
  exact hi (listed_logCylinder_twists_at_mark s inj listed i)
end
end Ericksen.Plane
