import Ericksen.FiniteLengthSphereObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior AmbientGerm
open scoped NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- The material Cartesian position over a realized spatial inverse germ. -/
def materialReading {d : V} {D Y : Generator 1} (e : realizedSphereInverses d D Y) : V :=
  e.property.choose.chart.base.coords

/-- Every chart representing the germ has the same material mark. -/
theorem material_reading_eq {d : V} {D Y : Generator 1} {e : realizedSphereInverses d D Y}
    (f : BasedFrame d) (h : realizesSphereInverse D Y e.val f) : materialReading e=f.chart.base.coords := by
  let g:=e.property.choose
  have hg : realizesSphereInverse D Y e.val g:=e.property.choose_spec
  have eq := (Germ.coe_eq.mp (hg.2.1.symm.trans h.2.1)).self_of_nhds
  have atMark (k : BasedFrame d) (pt : k.point=e.val.base.1) :
      inverseCoord k.chart e.val.base.1=k.chart.base.coords:=pt ▸ congrArg Material.coords (k.chart.leftInv _ k.chart.hasBase)
  exact (atMark g hg.1).symm.trans (eq.trans (atMark f h.1))

/-- On the open graph of a representative the material reading is the
evaluation of that ambient inverse at the projected sphere point. -/
theorem material_reading_graph {d : V} {D Y : Generator 1} (e : realizedSphereInverses d D Y)
    (F : V → V) (eq : e.val.value=↑F) : materialReading e=F e.val.base.1 := by
  obtain ⟨f,h⟩:=e.property
  rw [material_reading_eq f h]
  have atMark : inverseCoord f.chart e.val.base.1=f.chart.base.coords:=h.1 ▸ congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  exact atMark.symm.trans ((Germ.coe_eq.mp (h.2.1.symm.trans eq)).self_of_nhds)

/-- The actual inverse derivative has spectrum-controlled operator norm
throughout a neighborhood of the mark. The neighborhood may vary with
the chart. No bound on its frame derivatives or its generator is required. -/
theorem physical_inverse_local_speed (d : V) (pos : ∀ i,0<d i) :
    ∃ c : ℝ≥0,0<c ∧ ∀ f : BasedFrame d,∃ r>0,
      LipschitzOnWith c (inverseCoord f.chart) (ball f.point r) := by
  obtain ⟨k,pk,stretch⟩:=spectral_speed_bounds d pos
  let c : ℝ≥0:=⟨k,pk.le⟩
  refine ⟨c,pk,fun f=>?_⟩
  have near : ∀ᶠ y in 𝓝 f.point,DifferentiableAt ℝ (inverseCoord f.chart) y ∧ ‖fderiv ℝ (inverseCoord f.chart) y‖≤k:=by
    filter_upwards [f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase),f.frame] with y hy frame
    let A:=jac (placed f.chart) (inverseCoord f.chart y)
    let J:=jac (inverseCoord f.chart) y
    have inv : A*J=1:=chart_forward_inverse_matrix _ hy
    refine ⟨(f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by simp),?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ pk.le
    intro v
    have h:=(stretch A (f.axes y) frame.2.1 frame.2.2.1 (J.mulVec v)).2
    rw [mulVec_mulVec,inv,one_mulVec] at h
    simpa only [J,mat_action] using h
  obtain ⟨r,pr,each⟩:=Metric.mem_nhds_iff.mp near
  exact ⟨r,pr,(convex_ball f.point r).lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx=>(each hx).1) (fun x hx=>(each hx).2)⟩

/-- A single spectrum constant bounds material displacement by spatial
displacement for all pairs in a suitable open neighborhood of each germ. -/
theorem material_reading_local_dist (d : V) (pos : ∀ i,0<d i) :
    ∃ c : ℝ≥0,0<c ∧ ∀ (D Y : Generator 1) (e : realizedSphereInverses d D Y),
      ∃ U ∈ 𝓝 e,∀ u∈U,∀ v∈U,dist (materialReading u) (materialReading v)≤
        c*dist (inverseSphereProjection d D Y u) (inverseSphereProjection d D Y v) := by
  obtain ⟨c,pc,bound⟩:=physical_inverse_local_speed d pos
  refine ⟨c,pc,fun D Y e=>?_⟩
  obtain ⟨f,h⟩:=e.property
  obtain ⟨r,pr,lip⟩:=bound f
  let U:=graph (mark:=(Subtype.val : 𝕊 → V)) (inverseCoord f.chart) (ball e.val.base r)
  have hu : e.val∈U:=⟨mem_ball_self pr,h.2.1⟩
  refine ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt ((graph_open _ isOpen_ball).mem_nhds hu),?_⟩
  intro u hu v hv
  rw [material_reading_graph u _ hu.2,material_reading_graph v _ hv.2]
  rw [h.1] at lip
  exact lip.dist_le_mul _ hu.1 _ hv.1
end
end Ericksen.Plane.Dilation
