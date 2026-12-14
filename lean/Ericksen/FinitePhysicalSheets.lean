import Ericksen.ProperPuncturedDevelopment
import Mathlib.Topology.LocallyConstant.Basic

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On punctured Cartesian spaces the forward map is open and locally
injective. Both facts use the actual nonzero Cartesian determinant. -/
theorem punctured_map_local_sheets (F : V→V) (Y D : Generator 1) (q p : V) (data : puncturedLocalPlacement F Y D q)
    (avoid : ∀ x,x≠q → F x≠p) :
    let f:=puncturedSpaceMap F q p avoid
    IsOpenMap f ∧ ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U := by
  intro f
  have chart (x : {x : V // x≠q}) : ∃ e : PartialHomeomorph V V,(e : V→V)=F ∧ x.val∈e.source:=by
    have reg:=(data x.val x.2).1
    have vol : (jac F x.val).det=1:=chartJac_eq (reg.differentiableAt (by decide)) ▸ (data x.val x.2).2.1
    obtain ⟨e,eq,h,_⟩:=regular_parameters reg (vol.trans_ne one_ne_zero)
    exact ⟨e,eq,h⟩
  constructor
  · apply isOpenMap_iff_nhds_le.mpr;intro x
    obtain ⟨e,eq,mem⟩:=chart x
    apply le_of_eq
    apply Filter.map_injective (Subtype.val_injective : Function.Injective (Subtype.val : {y : V // y≠p}→V))
    rw [Filter.map_map]
    change map Subtype.val (𝓝 (f x))=map (F ∘ Subtype.val) (𝓝 x)
    rw [←Filter.map_map,map_nhds_subtype_coe_eq_nhds (p:=fun w : V=>w≠q) x.2 (eventually_ne_nhds x.2),
      map_nhds_subtype_coe_eq_nhds (p:=fun w : V=>w≠p) (f x).2 (eventually_ne_nhds (f x).2)]
    change 𝓝 (F x.val)=map F (𝓝 x.val)
    rw [←eq,e.map_nhds_eq mem]
  · intro x;obtain ⟨e,eq,mem⟩:=chart x
    refine ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val,mem,?_⟩
    intro a ha b hb he
    apply Subtype.ext;apply e.injOn ha hb
    rw [eq];exact congrArg Subtype.val he

/-- A proper locally injective map has finite fibers. Each fiber point
is isolated by one of its injective neighborhoods. -/
theorem proper_fiber_finite {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (f : X→B) (proper : IsProperMap f) (branches : ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U) (y : B) :
    (f ⁻¹' {y}).Finite := by
  apply (proper.isCompact_preimage isCompact_singleton).finite
  apply singletons_open_iff_discrete.mp;intro x
  obtain ⟨U,op,inside,inj⟩:=branches x.val
  have eq : ({x} : Set (f ⁻¹' {y}))=Subtype.val ⁻¹' U:=by
    ext a;constructor
    · rintro rfl;exact inside
    · intro h;apply Subtype.ext
      exact inj h inside (a.property.trans x.property.symm)
  rw [eq];exact op.preimage continuous_subtype_val

/-- A proper open locally injective map has evenly covered neighborhoods
in the explicit sense. The disjoint open sets indexed by the marked
fiber each map bijectively onto the same open target neighborhood. -/
theorem proper_open_sheet_neighborhood {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    (f : X→B) (proper : IsProperMap f) (op : IsOpenMap f) (branches : ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U) (y : B) :
    ∃ H : Set B,IsOpen H ∧ y∈H ∧ ∃ S : (f ⁻¹' {y})→Set X,
      (∀ i,IsOpen (S i) ∧ i.val∈S i ∧ BijOn f (S i) H) ∧
      Pairwise (fun i j=>Disjoint (S i) (S j)) ∧ f ⁻¹' H=⋃ i,S i := by
  classical
  let I:=f ⁻¹' {y}
  have fin:=proper_fiber_finite f proper branches y
  letI : Finite I:=fin.to_subtype
  obtain ⟨V,hv,dis⟩:=fin.t2_separation
  choose U ho hu hi using branches
  let W:=fun i : I=>V i.val ∩ U i.val
  have wo (i : I) : IsOpen (W i):=(hv i.val).2.inter (ho i.val)
  have wi (i : I) : i.val∈W i:=⟨(hv i.val).1,hu i.val⟩
  let O:=⋃ i : I,W i
  have miss : y∉f '' Oᶜ:=by
    rintro ⟨x,out,e⟩;apply out;exact mem_iUnion.mpr ⟨⟨x,e⟩,wi ⟨x,e⟩⟩
  have catchAll:=(proper.isClosedMap _ (isOpen_iUnion wo).isClosed_compl).isOpen_compl.mem_nhds miss
  have visits (i : I) : f '' W i∈𝓝 y:=(op _ (wo i)).mem_nhds ⟨i.val,wi i,i.property⟩
  have allVisits : ∀ᶠ z in 𝓝 y,∀ i : I,z∈f '' W i:=eventually_all.mpr visits
  have both : {z : B | z∉f '' Oᶜ ∧ ∀ i : I,z∈f '' W i}∈𝓝 y:=Filter.Eventually.and catchAll allVisits
  obtain ⟨H,subH,oh,hy⟩:=mem_nhds_iff.mp both
  let S:=fun i : I=>W i ∩ f ⁻¹' H
  refine ⟨H,oh,hy,S,?_,?_,?_⟩
  · intro i
    refine ⟨(wo i).inter (oh.preimage proper.continuous),⟨wi i,show f i.val∈H by rwa [show f i.val=y from i.property]⟩,
      fun {_} h=>h.2,(hi _).mono (fun _ h=>h.1.2),?_⟩
    intro z hz;obtain ⟨x,wx,eq⟩:=(subH hz).2 i
    exact ⟨x,⟨wx,show f x∈H by rwa [eq]⟩,eq⟩
  · intro i j ne
    exact (dis i.property j.property (fun h=>ne (Subtype.ext h))).mono (fun _ h=>h.1.1) (fun _ h=>h.1.1)
  · ext x;constructor
    · intro hx
      have inO : x∈O:=Classical.byContradiction fun h=>(subH hx).1 ⟨x,h,rfl⟩
      obtain ⟨i,wi⟩:=mem_iUnion.mp inO
      exact mem_iUnion.mpr ⟨i,wi,hx⟩
    · intro hx;obtain ⟨_,hi⟩:=mem_iUnion.mp hx;exact hi.2

/-- Over a neighborhood of each target point the fiber is in bijection
with the fiber at the mark. Separate the finite preimages by disjoint
open inverse neighborhoods. Properness excludes all other preimages
uniformly on that target neighborhood. -/
theorem proper_open_sheet_equivalences {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    (f : X→B) (proper : IsProperMap f) (op : IsOpenMap f) (branches : ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U) (y : B) :
    ∀ᶠ z in 𝓝 y,Nonempty ((f ⁻¹' {y}) ≃ (f ⁻¹' {z})) := by
  classical
  obtain ⟨H,oh,hy,S,hS,dis,cover⟩:=proper_open_sheet_neighborhood f proper op branches y
  filter_upwards [oh.mem_nhds hy] with z hz
  choose s hs val using (fun i=>(hS i).2.2.surjOn hz)
  let lift:=fun i : f ⁻¹' {y}=>(⟨s i,val i⟩ : f ⁻¹' {z})
  refine ⟨Equiv.ofBijective lift ⟨?_,?_⟩⟩
  · intro i j eq
    by_contra ne
    have same : s i=s j:=congrArg Subtype.val eq
    exact Set.disjoint_left.mp (dis ne) (hs i) (same.symm ▸ hs j)
  · intro x
    have incl : x.val∈f ⁻¹' H:=show f x.val∈H by rwa [show f x.val=z from x.property]
    rw [cover] at incl
    obtain ⟨i,h⟩:=mem_iUnion.mp incl
    exact ⟨i,Subtype.ext ((hS i).2.2.injOn (hs i) h ((val i).trans x.property.symm))⟩

/-- A proper open locally injective map has constant finite sheet count
over a preconnected target. The count may be zero without surjectivity. -/
theorem proper_sheet_count_constant {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X] [PreconnectedSpace B]
    (f : X→B) (proper : IsProperMap f) (op : IsOpenMap f) (branches : ∀ x,∃ U,IsOpen U ∧ x∈U ∧ InjOn f U) (y z : B) :
    Nat.card (f ⁻¹' {y})=Nat.card (f ⁻¹' {z}) := by
  let n:=fun b : B=>Nat.card (f ⁻¹' {b})
  have lc : IsLocallyConstant n:=(IsLocallyConstant.iff_eventually_eq n).mpr fun b=>(proper_open_sheet_equivalences f proper op branches b).mono
    fun t h=>(Nat.card_congr h.some).symm
  exact IsLocallyConstant.iff_is_const.mp lc y z

/-- All fibers of the punctured Cartesian development have the same
positive finite size. Forward injectivity follows if any one target
fiber has exactly one physical preimage. -/
theorem physical_sheet_count (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) :
    let rf:=local_placement_misses_center F Y D q p cy cd data
    let f:=puncturedSpaceMap F q p fun x nx=>(rf x nx).1
    (∀ y,(f ⁻¹' {y}).Finite ∧ 0<Nat.card (f ⁻¹' {y})) ∧
    (∀ y z,Nat.card (f ⁻¹' {y})=Nat.card (f ⁻¹' {z})) ∧
    ((∃ y,Nat.card (f ⁻¹' {y})=1) → InjOn F {x | x≠q}) := by
  intro rf f
  have proper:=punctured_development_proper F Y D q p U T g c cy cd ou du ot dt sg sc rf
  have onto:=punctured_development_onto F Y D q p U T g c cy cd ou du ot dt sg sc data
  obtain ⟨op,branch⟩:=punctured_map_local_sheets F Y D q p data (fun x nx=>(rf x nx).1)
  have fin (y) :=proper_fiber_finite f proper branch y
  have rank : 1<Module.rank ℝ V:=by rw [rank_fin_fun];norm_num
  have hconn : IsPreconnected {y : V | y≠p}:=(isConnected_compl_singleton_of_one_lt_rank rank p).isPreconnected
  letI : PreconnectedSpace {y : V // y≠p}:=isPreconnected_iff_preconnectedSpace.mp hconn
  have count (y z) :=proper_sheet_count_constant f proper op branch y z
  refine ⟨fun y=>⟨fin y,?_⟩,count,?_⟩
  · obtain ⟨x,nx,hit⟩:=onto y.property
    letI : Finite (f ⁻¹' {y}):=(fin y).to_subtype
    letI : Nonempty (f ⁻¹' {y}):=⟨⟨⟨x,nx⟩,Subtype.ext hit⟩⟩
    exact Nat.card_pos
  · rintro ⟨y,one⟩ x nx w nw eq
    let z:=f ⟨x,nx⟩
    have small : Nat.card (f ⁻¹' {z})=1:=(count z y).trans one
    have sub := (Nat.card_eq_one_iff_unique.mp small)
    let a : f ⁻¹' {z}:=⟨⟨x,nx⟩,rfl⟩
    let b : f ⁻¹' {z}:=⟨⟨w,nw⟩,Subtype.ext eq.symm⟩
    exact congrArg (fun v : f ⁻¹' {z}=>v.val.val) (sub.1.elim a b)

end
end Ericksen.Plane.Dilation
