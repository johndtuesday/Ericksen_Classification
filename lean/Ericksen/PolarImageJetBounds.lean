import Ericksen.PolarSliceRulerGerm
import Ericksen.PolarBoundedRulerExtensions

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open private Ericksen.Plane.cartesian_differential_smooth from Ericksen.TangentSectionJets

/-- A bounded family of extended physical rulers controls each fixed
derivative of its inverse placement on a single log-polar coordinate ball. -/
theorem pole_extended_position_jets (d : V) (p : P) (R r B : ℝ) (A : ℕ→V→RulerData)
    (inside : ∀ x∈ball p R,polePlanarOffset x-polePlanarOffset p∈ball 0 r)
    (an : ∀ n,AnalyticOnNhd ℝ (A n) (ball 0 r))
    (law : ∀ n y,y∈ball 0 r → ‖A n y‖≤B ∧ spatialLaw (cartesianRate d) (A n) y) (j : ℕ) :
    UniformJets j (ball p R) (fun n x=>inverseProjection (A n (polePlanarOffset x-polePlanarOffset p))) := by
  let X:=fun x=>polePlanarOffset x-polePlanarOffset p
  let Z (n : ℕ) (x : P) : P×RulerData:=(x,A n (X x))
  let J (w : P×RulerData):=(cartesianDifferential d w.2).comp (fderiv ℝ X w.1)
  let D (w : P×RulerData) : P→L[ℝ] P×RulerData :=
    (ContinuousLinearMap.inl ℝ P RulerData)+(ContinuousLinearMap.inr ℝ P RulerData).comp (J w)
  have sm : ContDiff ℝ ∞ X:=contDiff_iff_contDiffAt.mpr fun x=>((pole_planar_offset_analytic x).sub analyticAt_const).contDiffAt
  have sj : ContDiff ℝ ∞ J:=((Ericksen.Plane.cartesian_differential_smooth d).comp contDiff_snd).clm_comp
    ((sm.fderiv_right (by simp)).comp contDiff_fst)
  have sd : ContDiff ℝ ∞ D:=contDiff_const.add (contDiff_const.clm_comp sj)
  have values : UniformValues (ball p R) Z:=by
    refine ⟨max (‖p‖+|R|) B,(by positivity : 0≤‖p‖+|R|).trans (le_max_left ..),?_⟩
    intro n x hx;apply max_le_max _ (law n _ (inside x hx)).1
    have le:=norm_add_le (x-p) p
    rw [sub_add_cancel] at le
    rw [mem_ball,dist_eq_norm] at hx;linarith [le_abs_self R]
  have smooth (n x) (hx : x∈ball p R) : ContDiffAt ℝ ∞ (Z n) x:=
    contDiffAt_id.prodMk ((an n _ (inside x hx)).contDiffAt.comp x sm.contDiffAt)
  have diff (n x) (hx : x∈ball p R) : HasFDerivAt (Z n) (D (Z n x)) x:=by
    have dg:=(derivative_of_spatialLaw (law n _ (inside x hx)).2).comp x (sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_id x).prodMk dg).congr_fderiv (by ext v <;> simp [Z,D,J,X])
  exact jets_of_bounded_state isOpen_ball values smooth D sd diff j (inverseProjection ∘ Prod.snd) (inverseProjection.contDiff.comp contDiff_snd)

/-- A bound on the scaled physical bracket at the single slice center
yields one disk with uniform target displacement jets of every fixed order.
All original sheets are retained. -/
theorem pole_image_position_jets {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (a : V→BasedFrame (fun i=>(d i)⁻¹))
    (ha : ∀ x,(a x).chart=reciprocalChart (g.frame x).chart ∧ (a x).point=tubeLogPosition x)
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) (pd : ∀ n,0<δ n) (p : P) {M : ℝ} (pm : 0≤M)
    (bd : ∀ n,δ n*‖brackets (a (poleZoomLabel (δ n) (h n) (k n) (sliceMap p))).state‖≤M) :
    ∃ R>0,∀ j,UniformJets j (ball p R) (fun n=>(polePairedSlice g (δ n) (h n) (k n)
      (polePlacedSlice g (δ n) (h n) (k n) p)).position) := by
  let e:=fun i=>(d i)⁻¹
  have ep (i) : 0<e i:=inv_pos.mpr (pos i)
  have ei : Function.Injective e:=fun _ _ eq=>inj (inv_injective eq)
  let f:=fun n=>a (poleZoomLabel (δ n) (h n) (k n) (sliceMap p))
  let X:=fun n=>radiusRulers (f n) (δ n)
  obtain ⟨r,pr,B,_,ext⟩:=pole_compact_ruler_extensions e _ (compact_boundedBasedData e (isolated_both_rulers ep ei).1 pm)
  have rep (n) : PoleRulerExtension e r B (X n):=by
    obtain ⟨mem,law,_⟩:=rescaled_frame_observation ep ei (f n) (δ n) M (pd n) (bd n)
    exact ext _ mem law
  choose A germ an law using rep
  let z:=fun x=>polePlanarOffset x-polePlanarOffset p
  have ct : Tendsto z (𝓝 p) (𝓝 0):=by simpa [z] using ((pole_planar_offset_analytic p).continuousAt.sub (show ContinuousAt (fun _ : P=>polePlanarOffset p) p from continuousAt_const)).tendsto
  obtain ⟨R,prR,inside⟩:=Metric.mem_nhds_iff.mp (ct.eventually (ball_mem_nhds 0 pr))
  refine ⟨R,prR,fun j=>(pole_extended_position_jets e p R r B A (fun _ hx=>inside hx) an law j).congrOn isOpen_ball ?_⟩
  intro n
  have reg : AnalyticOnNhd ℝ (fun x=>inverseProjection (A n (z x))) (ball p R):=fun x hx=>
    (inverseProjection.analyticAt _).comp ((an n _ (inside hx)).comp ((pole_planar_offset_analytic x).sub analyticAt_const))
  have target:=pole_paired_slice_analytic pos inj g a ha (pd n) (h n) (k n) (polePlacedSlice g (δ n) (h n) (k n) p)
  apply reg.eqOn_of_preconnected_of_eventuallyEq (fun x _=>target x) (convex_ball _ _).isPreconnected (mem_ball_self prR)
  filter_upwards [(germ n).comp_tendsto ct,pole_paired_ruler_germ g a ha (pd n) (h n) (k n) p] with y hy gy
  exact (congrArg inverseProjection hy).trans gy.symm

end
end Ericksen.Plane.Dilation
