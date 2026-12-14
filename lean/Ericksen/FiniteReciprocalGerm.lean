import Ericksen.IntrinsicReciprocal

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- At every sufficiently late original mark, the intrinsic Cartesian
reciprocal agrees on a full finite flow-chart germ with the measured
section reciprocal. The input is inverse-generator intertwining near
each physical mark. The two denominators and target metric are controlled
by the actual sequence on its aligned disk. -/
theorem intrinsic_reciprocal_germ {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (push : ∀ n,∀ᶠ y in 𝓝 (g n).point,fderiv ℝ (inverseCoord (g n).chart) y (t.field y)=
      s.field (inverseCoord (g n).chart y)) :
    ∀ᶠ n in atTop,
      let T:=targetOrbitSlice q m.toMarkedCylinder n
      let Z:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) T
      let f:=g (q.index n)
      (fun z => intrinsicReciprocal f.chart s t (f.point+f.scale • T.flowChart z))
        =ᶠ[𝓝 (sliceMap m.label)] Z.reciprocalAmplitude ∘ orbitProjection := by
  let S:=sourceOrbitSlice q m.toMarkedCylinder
  let T:=targetOrbitSlice q m.toMarkedCylinder
  let p:=m.label
  have small : Tendsto (fun n => (g (q.index n)).scale) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have dotpos {v : V} (nv : v≠0) : 0<dot v v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => nv (dotProduct_self_eq_zero.mp h.symm))
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  obtain ⟨us,ds,pus,_,bs⟩:=(sourceSectionDevelopment m D 0 0 nz).margin_tail small (dotpos q.material_nonzero) one_ne_zero
  obtain ⟨ut,dt,put,pdt,bt⟩:=(targetSectionDevelopment m D 0 0).margin_tail small (dotpos q.spatial_nonzero) nm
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

/-- The original forward-generator germ suffices for the entire finite
reciprocal identification through the actual inverse deformation. -/
theorem intrinsic_reciprocal_of_forward {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) :
    ∀ᶠ n in atTop,
      let T:=targetOrbitSlice q m.toMarkedCylinder n
      let Z:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) T
      let f:=g (q.index n)
      (fun z => intrinsicReciprocal f.chart s t (f.point+f.scale • T.flowChart z))
        =ᶠ[𝓝 (sliceMap m.label)] Z.reciprocalAmplitude ∘ orbitProjection :=
  intrinsic_reciprocal_germ m D nz high (fun n => inverse_push_germ _ s t (push n))

end
end Ericksen.Plane
