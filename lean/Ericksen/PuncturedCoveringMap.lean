import Ericksen.GlobalSpherePressure
import Mathlib.Topology.Homotopy.Lifting

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A proper surjective open map which is locally injective is a covering
map of Hausdorff total spaces. The discrete sheet index and continuous
branch inverses are constructed on a common open neighborhood. -/
theorem proper_open_covering {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    (f : X→B) (proper : IsProperMap f) (onto : Function.Surjective f) (op : IsOpenMap f)
    (branches : ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U) : IsCoveringMap f := by
  classical
  intro y
  obtain ⟨x₀,atBase⟩:=onto y
  let I:=f ⁻¹' {y}
  let i₀ : I:=⟨x₀,atBase⟩
  letI : Nonempty X:=⟨x₀⟩
  letI : Finite I:=(proper_fiber_finite f proper branches y).to_subtype
  letI : DiscreteTopology I:=inferInstance
  obtain ⟨H,oh,hy,S,hS,dis,cover⟩:=proper_open_sheet_neighborhood f proper op branches y
  let tag:=fun x : X=>if h : ∃ i,x∈S i then h.choose else i₀
  have read {i : I} {x : X} (h : x∈S i) : tag x=i:=by
    have ex : ∃ j,x∈S j:=⟨i,h⟩
    simp only [tag,dif_pos ex];by_contra ne
    exact Set.disjoint_left.mp (dis ne) ex.choose_spec h
  let lift:=fun i : I=>Function.invFunOn f (S i)
  have inv (i : I) :=(hS i).2.2.invOn_invFunOn
  have clift (i : I) : ContinuousOn (lift i) H:=by
    rw [←(hS i).2.2.image_eq]
    exact (op.restrict (hS i).1).continuousOn_image_of_leftInvOn (inv i).1
  let e : Trivialization I f := {
    toFun := fun x=>(f x,tag x)
    invFun := fun b=>lift b.2 b.1
    source := f ⁻¹' H
    target := H ×ˢ univ
    map_source' := fun _ h=>⟨h,mem_univ _⟩
    map_target' := fun b hb=>show f (lift b.2 b.1)∈H by rw [show f (lift b.2 b.1)=b.1 from (inv b.2).2 hb.1];exact hb.1
    left_inv' := by
      intro x hx;rw [cover] at hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      change lift (tag x) (f x)=x;rw [read hi];exact (inv i).1 hi
    right_inv' := by
      intro b hb;exact Prod.ext ((inv b.2).2 hb.1) (read ((hS b.2).2.2.surjOn.mapsTo_invFunOn hb.1))
    open_source := oh.preimage proper.continuous
    open_target := oh.prod isOpen_univ
    continuousOn_toFun := by
      intro x hx;rw [cover] at hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have near : tag =ᶠ[𝓝 x] fun _=>i:=Filter.Eventually.mono ((hS i).1.mem_nhds hi) (fun _ h=>read h)
      exact (proper.continuous.continuousAt.prodMk (continuousAt_const.congr_of_eventuallyEq near)).continuousWithinAt
    continuousOn_invFun := by
      intro b hb
      have near : ∀ᶠ a : B×I in 𝓝 b,a.2=b.2:=continuous_snd.continuousAt (show {b.2}∈𝓝 b.2 from (isOpen_discrete _).mem_nhds rfl)
      have eq : (fun a : B×I=>lift a.2 a.1) =ᶠ[𝓝 b] fun a=>lift b.2 a.1:=near.mono fun a ha=>by simp only [ha]
      exact (((clift b.2 b.1 hb.1).continuousAt (oh.mem_nhds hb.1)).comp continuous_fst.continuousAt |>.congr_of_eventuallyEq eq).continuousWithinAt
    baseSet := H
    open_baseSet := oh
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _=>rfl }
  exact ⟨inferInstance,e,hy⟩

/-- The forward local laws of the complete punctured development give
a genuine finite covering of the punctured target. -/
theorem punctured_development_covering (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) :
    let rf:=local_placement_misses_center F Y D q p cy cd data
    let f:=puncturedSpaceMap F q p fun x nx=>(rf x nx).1
    IsCoveringMap f ∧ ∀ y,(f ⁻¹' {y}).Finite := by
  intro rf f
  have proper:=punctured_development_proper F Y D q p U T g c cy cd ou du ot dt sg sc rf
  have onto:=punctured_development_onto F Y D q p U T g c cy cd ou du ot dt sg sc data
  have surj : Function.Surjective f:=by
    intro y;obtain ⟨x,nx,eq⟩:=onto y.property;exact ⟨⟨x,nx⟩,Subtype.ext eq⟩
  obtain ⟨op,br⟩:=punctured_map_local_sheets F Y D q p data (fun x nx=>(rf x nx).1)
  exact ⟨proper_open_covering f proper surj op br,proper_fiber_finite f proper br⟩

/-- A connected covering of a simply connected locally path-connected
base is injective. Lift the identity and use uniqueness of lifts on the
connected total space to obtain a left inverse. -/
theorem injective_cover_of_simply_connected {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [PreconnectedSpace X] [SimplyConnectedSpace B] [LocPathConnectedSpace B]
    (f : X→B) (cover : IsCoveringMap f) : Function.Injective f := by
  intro x w same
  obtain ⟨s,⟨base,sec⟩,_⟩:=cover.existsUnique_continuousMap_lifts (ContinuousMap.id B) (f x) x rfl
  have eq : s ∘ f=id:=cover.eq_of_comp_eq (s.continuous.comp cover.continuous) continuous_id
    (by funext v;exact congrFun sec (f v)) x base
  exact (congrFun eq x).symm.trans ((congrArg s same).trans (congrFun eq w))

/-- The remaining topological input is isolated: simple connectivity
of the punctured Cartesian target suffices for global bijectivity under
the forward local laws and hence for the physical inverse quotient. -/
theorem punctured_volume_of_simple_connectivity (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) (scx : SimplyConnectedSpace {y : V // y≠p}) :
    puncturedVolumePlacement F Y D q p := by
  letI := scx
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have hconn : IsPreconnected {x : V | x≠q}:=(isConnected_compl_singleton_of_one_lt_rank rank q).isPreconnected
  letI : PreconnectedSpace {x : V // x≠q}:=isPreconnected_iff_preconnectedSpace.mp hconn
  letI : LocPathConnectedSpace {y : V // y≠p}:=(show IsOpen {y : V | y≠p} from isOpen_ne).locPathConnectedSpace
  have rf:=local_placement_misses_center F Y D q p cy cd data
  let f:=puncturedSpaceMap F q p fun x nx=>(rf x nx).1
  have inj:=injective_cover_of_simply_connected f (punctured_development_covering F Y D q p U T g c cy cd ou du ot dt sg sc data).1
  refine ⟨⟨fun {x} hx=>(rf x hx).1,?_,punctured_development_onto F Y D q p U T g c cy cd ou du ot dt sg sc data⟩,data⟩
  intro x nx w nw eq
  exact congrArg Subtype.val (@inj ⟨x,nx⟩ ⟨w,nw⟩ (Subtype.ext eq))

end
end Ericksen.Plane.Dilation
