import Ericksen.MovingReciprocal
import Ericksen.PhysicalCircleTest

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair
open scoped ContDiff

/-- The marked reciprocal and bracket times its inverse square diverge along the same moving phase subsequence. -/
theorem moving_amplitude_bounds {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n))
      (movingTargetSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D.radius/2)))
    (large : Tendsto (fun n =>
      let Z:=sectionZoom (movingSourceSlice q m.toMarkedCylinder n) (movingTargetSlice q m.toMarkedCylinder n)
      Z.m m.label^2/Z.δ) atTop atTop) :
    let Z n:=sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n)) (movingTargetSlice q m.toMarkedCylinder (φ n))
    let R n:=(Z n).reciprocalAmplitude m.label
    let B n:=‖brackets (g (q.index (φ n))).state‖
    Tendsto R atTop atTop ∧ Tendsto (fun n => B n*(R n)⁻¹^2) atTop atTop ∧
      ∀ᶠ n in atTop,0<(R n)⁻¹ ∧ 1≤B n*(R n)⁻¹^2 := by
  let Z n:=sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n)) (movingTargetSlice q m.toMarkedCylinder (φ n))
  let R n:=(Z n).reciprocalAmplitude m.label
  let B n:=‖brackets (g (q.index (φ n))).state‖
  let a n:=(Z n).m m.label
  have pa n : 0<a n:=add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sqrt_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (nz _))))
  have mark : m.label∈ball m.label (D.radius/2):=mem_ball_self (half_pos D.positive)
  have inside : (phaseCylinder m s.nominal t.nominal D.radius 0 0).base∈(phaseCylinder m s.nominal t.nominal D.radius 0 0).patch:=
    mem_ball_self D.positive
  have src:=(movingSourceDevelopment m D 0 0 nz).marked_connection_limit inside q.material_nonzero
  have tgt:=(movingTargetDevelopment m D 0 0).marked_connection_limit inside q.spatial_nonzero
  have cb : Tendsto (fun n => (Z n).b m.label) atTop (𝓝 0):=by
    simpa only [sub_zero] using (tgt.sub src).comp mono.tendsto_atTop
  have cp:= (phase.value.tendsto_at mark).norm
  have normphase : Tendsto (fun n => ‖(Z n).phase m.label m.label‖) atTop (𝓝 ‖e‖):=cp
  have den:=normphase.eventually (isOpen_ne.mem_nhds (norm_ne_zero_iff.mpr ne))
  have ca : Tendsto a atTop (𝓝 0):=by
    have rate:=cb.norm.div normphase (norm_ne_zero_iff.mpr ne)
    simp only [norm_zero,zero_div] at rate
    apply rate.congr'
    filter_upwards [den] with n hn
    have h : ‖(Z n).b m.label‖=a n*‖(Z n).phase m.label m.label‖:=by
      change _=a n*‖(a n)⁻¹ • (Z n).b m.label‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pa n)),←mul_assoc,mul_inv_cancel₀ (pa n).ne',one_mul]
    exact (div_eq_iff hn).mpr h
  obtain ⟨k,pk,cv,_⟩:=moving_stationary_law m D nz high φ mono e ne phase
  have val : Tendsto (fun n => a n*R n) atTop (𝓝 (k*Real.exp (m.label 0))):=
    (cv _ isCompact_singleton (singleton_subset_iff.mpr mark)).value.tendsto_at (mem_singleton _)
  have pl:=mul_pos pk (Real.exp_pos (m.label 0))
  have ia:=tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ca,Eventually.of_forall pa⟩)
  have unbounded : Tendsto R atTop atTop:=by
    apply (ia.atTop_mul_pos pl val).congr
    intro n; change (a n)⁻¹*(a n*R n)=R n
    rw [←mul_assoc,inv_mul_cancel₀ (pa n).ne',one_mul]
  have scale : Tendsto (fun n => (a n)^2/(Z n).δ) atTop atTop:=large.comp mono.tendsto_atTop
  have limit:=scale.atTop_mul_pos (inv_pos.mpr (sq_pos_of_pos pl)) ((val.pow 2).inv₀ (sq_pos_of_pos pl).ne')
  have floor : Tendsto (fun n => B n*(R n)⁻¹^2) atTop atTop:=by
    apply limit.congr
    intro n; change a n^2/(B n)⁻¹*((a n*R n)^2)⁻¹=B n*(R n)⁻¹^2
    rw [div_inv_eq_mul,mul_pow,_root_.mul_inv_rev,←inv_pow]
    have a2 : a n^2≠0:=pow_ne_zero _ (pa n).ne'
    calc
      _=B n*((R n)^2)⁻¹*((a n)^2*((a n)^2)⁻¹):=by ring
      _=_:=by rw [mul_inv_cancel₀ a2,mul_one,inv_pow]
  exact ⟨unbounded,floor,(unbounded.eventually_gt_atTop 0).and (floor.eventually_ge_atTop 1) |>.mono
    (fun _ h => ⟨inv_pos.mpr h.1,h.2⟩)⟩

/-- The finite reciprocal on the moving flow chart agrees as a germ with the intrinsic physical reading. -/
theorem moving_intrinsic_germ {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (push : ∀ n,∀ᶠ y in 𝓝 (g n).point,fderiv ℝ (inverseCoord (g n).chart) y ((t.motion n).field y)=
      (s.motion n).field (inverseCoord (g n).chart y)) :
    ∀ᶠ n in atTop,
      let T:=movingTargetSlice q m.toMarkedCylinder n
      let Z:=sectionZoom (movingSourceSlice q m.toMarkedCylinder n) T
      let f:=g (q.index n)
      (fun z => intrinsicReciprocal f.chart (s.motion (q.index n)) (t.motion (q.index n)) (f.point+f.scale • T.flowChart z))
        =ᶠ[𝓝 (sliceMap m.label)] Z.reciprocalAmplitude ∘ orbitProjection := by
  let S:=movingSourceSlice q m.toMarkedCylinder
  let T:=movingTargetSlice q m.toMarkedCylinder
  let p:=m.label
  have small : Tendsto (fun n => (g (q.index n)).scale) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have dotpos {v : V} (nv : v≠0) : 0<dot v v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => nv (dotProduct_self_eq_zero.mp h.symm))
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  obtain ⟨us,ds,pus,_,bs⟩:=(movingSourceDevelopment m D 0 0 nz).margin_tail small (dotpos q.material_nonzero) one_ne_zero
  obtain ⟨ut,dt,put,pdt,bt⟩:=(movingTargetDevelopment m D 0 0).margin_tail small (dotpos q.spatial_nonzero) nm
  filter_upwards [bs,bt] with n hs ht
  let f:=g (q.index n)
  have nd : f.scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have mark : p∈ball p D.radius:=mem_ball_self D.positive
  have rs z (hz : z∈ball p D.radius) : ContDiffAt ℝ 1 (S n).position z:=(D.jets 1).1.regular n z hz
  have rt z (hz : z∈ball p D.radius) : ContDiffAt ℝ 1 (T n).position z:=(D.jets 1).2.regular n z hz
  obtain ⟨_,zero,init⟩:=finite_slice_germ q m.toMarkedCylinder n (nz _)
  have bp : physicalPoint (T n) p=f.point:=by simp only [physicalPoint,undilate,show (T n).position p=0 from zero,smul_zero,add_zero]; rfl
  have df : ∀ᶠ y in 𝓝 f.point,DifferentiableAt ℝ (inverseCoord f.chart) y:=by
    filter_upwards [f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)] with y hy
    exact (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have phys:=restored_flow_agreement (T n) (S n) (inverseCoord f.chart) p rfl nd (rt p mark).continuousAt
    (init.mono fun _ h => h.symm) (bp ▸ df.and (push _))
  have proj : Tendsto orbitProjection (𝓝 (sliceMap p)) (𝓝 p):=by
    simpa only [labels_slice] using orbitProjection.continuous.continuousAt (x:=sliceMap p) |>.tendsto
  have lift : Tendsto (fun z => undilate (T n).origin (T n).scale ((T n).flowChart z)) (𝓝 (sliceMap p)) (𝓝 f.point):=by
    have h:=(flow_chart_regular (T n) (sliceMap p) 1 (by rw [labels_slice]; exact rt p mark)).continuousAt
    have rest : Continuous (undilate (T n).origin (T n).scale):=continuous_const.add (continuous_const.smul continuous_id)
    have k:=(rest.continuousAt.comp h).tendsto
    simpa only [Function.comp_def,flow_slice,show undilate (T n).origin (T n).scale ((T n).position p)=f.point from bp] using k
  filter_upwards [eventually_eventually_nhds.mpr phys,proj.eventually (isOpen_ball.mem_nhds mark),lift.eventually df] with z agree hz hdf
  exact intrinsic_reciprocal_at_flow f.chart (S n) (T n) z rfl nd (rs _ hz) (rt _ hz)
    (abs_pos.mp (pus.trans_le (hs _ hz).1)) (abs_pos.mp (put.trans_le (ht _ hz).1))
    (abs_pos.mp (pdt.trans_le (ht _ hz).2)) hdf agree


end
end Ericksen.Plane.ScrewExterior
