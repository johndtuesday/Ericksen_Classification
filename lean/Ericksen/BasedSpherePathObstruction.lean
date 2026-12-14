import Ericksen.PhysicalSphereMonodromy

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval
local notation "𝕊" => {x : V // dot x x=1}

/-- The inverse Gram at a mark depends only on the ambient placement germ. -/
theorem inverse_gram_germ_value {F G : V → V} {x : V} (h : F =ᶠ[𝓝 x] G) :
    pullMetric F x=pullMetric G x := by
  have j : chartJac F x=chartJac G x:=by
    ext i k
    exact DFunLike.congr_fun ((h.fun_comp (fun y=>y i)).fderiv_eq (𝕜:=ℝ)) _
  simp only [pullMetric,j]

/-- The realized inverse-germ space carries one metric reading which is
locally the physical inverse Gram for every chart representing a point.
This uses equality of full ambient germs, including transverse derivatives. -/
theorem realized_inverse_sheet_metric (d : V) (D Y : Generator 1) :
    ∃ T : realizedSphereInverses d D Y → Mat,∀ a,∀ f : BasedFrame d,
      realizesSphereInverse D Y a.val f → physicalSphereSheetAt (inverseSphereProjection d D Y) T D Y a f := by
  choose frame truth using fun a : realizedSphereInverses d D Y=>a.property
  let T (a : realizedSphereInverses d D Y):=pullMetric (inverseCoord (frame a).chart) a.val.base.1
  refine ⟨T,fun a f h=>⟨h.1,h.2.2,?_⟩⟩
  have mem : a.val∈graph (inverseCoord f.chart) univ:=⟨mem_univ _,h.2.1⟩
  filter_upwards [continuous_subtype_val.continuousAt (x:=a) |>.eventually ((graph_open _ isOpen_univ).mem_nhds mem)] with b near
  exact inverse_gram_germ_value (Germ.coe_eq.mp ((truth b).2.1.symm.trans near.2))

/-- If every sphere path from one physical germ lifts in the actual
inverse-germ space, one fixed principal twist vanishes at that mark in every
chart representing it. No global placement or covering space is assumed. -/
theorem based_paths_force_twist_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (a : realizedSphereInverses d D Y)
    (lifts : ∀ γ : C(I,𝕊),γ 0=a.val.base →
      ∃ L : C(I,realizedSphereInverses d D Y),L 0=a ∧ inverseSphereProjection d D Y ∘ L=γ) :
    ∃ i : Fin 3,∀ f : BasedFrame d,realizesSphereInverse D Y a.val f → principalTwist f.axes i f.point=0 := by
  obtain ⟨homeo,sep⟩:=inverse_sphere_local_projection pos inj D Y
  obtain ⟨s,cs,right,start⟩:=sphere_section_of_based_paths _ homeo sep a lifts
  obtain ⟨T,read_⟩:=realized_inverse_sheet_metric d D Y
  have reps (u : 𝕊) := (s u).property
  obtain ⟨i,van⟩:=section_physical_twist_exclusion (isolated_both_rulers pos inj).1 pos inj _ T D Y center s cs right
    (fun x=>(reps x).imp fun f=>read_ (s x) f)
  exact ⟨i,fun f h=>by have v:=van (inverseSphereProjection d D Y a) f;rw [start] at v;exact v (read_ a f h)⟩

/-- A fully twisting matched germ produces a particular based sphere path
without a full physical lift. This is a conclusion about the physical
inverse-germ space built from the given spectrum and motions. -/
theorem twisting_mark_has_unliftable_path {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (a : realizedSphereInverses d D Y)
    (f : BasedFrame d) (realizes : realizesSphereInverse D Y a.val f)
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ γ : C(I,𝕊),γ 0=a.val.base ∧ ¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ 1 e := by
  classical
  by_contra! all
  obtain ⟨i,zero⟩:=based_paths_force_twist_zero pos inj D Y center a
    (fun γ st=>(lift_prefix_one _ _ _).mp (all γ st))
  exact twist i (zero f realizes)
end
end Ericksen.Plane.Dilation
