import Ericksen.ExteriorAxisReduction

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Bundle unitInterval

/-- Matrices or vectors satisfying the prescribed fibre relation, with the
subspace topology inherited from labels and ordinary Cartesian readings. -/
abbrev SheetSpace {X Y : Type*} (R : X → Y → Prop) := {p : X × Y // R p.1 p.2}

/-- A continuous choice among a finite family of continuous, distinct readings
has locally constant index. Only continuity at the comparison point is used. -/
theorem branch_index_stable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite J] (F : J → X → Y) (G : X → Y) (key : X → J) {x : X}
    (reg : ∀ j,ContinuousAt (F j) x) (cont : ContinuousAt G x)
    (inj : Function.Injective (fun j=>F j x))
    (read : ∀ᶠ y in 𝓝 x,G y=F (key y) y) : ∀ᶠ y in 𝓝 x,key y=key x := by
  have avoid (j : J) : ∀ᶠ y in 𝓝 x,j≠key x → G y≠F j y := by
    by_cases h : j=key x
    · exact Eventually.of_forall fun _ n=>False.elim (n h)
    · have ne : G x≠F j x:=by rw [read.self_of_nhds]; exact inj.ne (Ne.symm h)
      exact ((cont.ne_iff_eventually_ne (reg j)).mp ne).mono fun _ hy _=>hy
  filter_upwards [Filter.eventually_all.mpr avoid,read] with y away hit
  apply Classical.byContradiction
  intro bad
  exact away _ bad hit

/-- A local finite enumeration by distinct continuous branches gives an evenly
covered neighborhood for the projection of the full solution space. -/
theorem finite_sheet_neighborhood {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite J] [Nonempty J] [TopologicalSpace J] [DiscreteTopology J]
    (R : X → Y → Prop) (U : Set X) (op : IsOpen U) {x : X} (xu : x∈U) (F : J → X → Y)
    (reg : ∀ j,ContinuousOn (F j) U) (inj : ∀ z∈U,Function.Injective (fun j=>F j z))
    (fib : ∀ z∈U,∀ y,R z y ↔ ∃ j,F j z=y) :
    IsEvenlyCovered (fun v : SheetSpace R=>v.val.1) x J := by
  classical
  let p (v : SheetSpace R):=v.val.1
  let q (v : SheetSpace R):=v.val.2
  have cp : Continuous p:=continuous_fst.comp continuous_subtype_val
  have cq : Continuous q:=continuous_snd.comp continuous_subtype_val
  let key (v : SheetSpace R):J:=if h : p v∈U then ((fib _ h _).mp v.property).choose else Classical.ofNonempty
  have hit (v : SheetSpace R) (h : p v∈U) : F (key v) (p v)=q v:=by
    simp only [key,dif_pos h]; exact ((fib _ h _).mp v.property).choose_spec
  have legal (z) (hz : z∈U) (j : J) : R z (F j z):=(fib z hz _).mpr ⟨j,rfl⟩
  let fallback : SheetSpace R:=⟨(x,F Classical.ofNonempty x),legal x xu _⟩
  let lift_ (z : X × J) : SheetSpace R:=if h : z.1∈U then ⟨(z.1,F z.2 z.1),legal _ h _⟩ else fallback
  have pair (z : X × J) (h : z.1∈U) : (lift_ z).val=(z.1,F z.2 z.1):=by simp [lift_,h]
  have keyC (v : SheetSpace R) (hv : p v∈U) : ContinuousAt key v := by
    have branches (j : J) := ((reg j).continuousAt (op.mem_nhds hv)).comp cp.continuousAt
    have stable:=branch_index_stable (fun j v=>F j (p v)) q key branches cq.continuousAt (inj _ hv)
      ((cp.continuousAt.eventually (op.mem_nhds hv)).mono fun z hz=>(hit z hz).symm)
    exact continuousAt_const.congr (stable.mono fun _ h=>h.symm)
  have liftC (z : X × J) (hz : z.1∈U) : ContinuousAt lift_ z:=by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have branch:=((reg z.2).continuousAt (op.mem_nhds hz)).comp continuous_fst.continuousAt
    have fixed : ∀ᶠ u : X × J in 𝓝 z,u.2=z.2:=continuous_snd.continuousAt.eventually ((isOpen_discrete {z.2}).mem_nhds (mem_singleton _))
    apply (continuous_fst.continuousAt.prodMk branch).congr
    filter_upwards [continuous_fst.continuousAt.eventually (op.mem_nhds hz),fixed] with u hu eq
    change (u.1,F z.2 u.1)=(lift_ u).val
    rw [pair u hu,eq]
  let chart : Trivialization J p :=
    { toFun:=fun v=>(p v,key v)
      invFun:=lift_
      source:=p ⁻¹' U
      target:=U ×ˢ univ
      map_source':=fun _ h=>⟨h,mem_univ _⟩
      map_target':=fun z hz=>show (lift_ z).val.1∈U by rw [pair z hz.1]; exact hz.1
      left_inv':=fun v hv=>Subtype.ext ((pair (p v,key v) hv).trans (Prod.ext rfl (hit v hv)))
      right_inv':=by
        intro z hz
        have coord:=pair z hz.1
        have marked : p (lift_ z)=z.1:=congrArg Prod.fst coord
        refine Prod.ext marked (inj z.1 hz.1 ?_)
        change F (key (lift_ z)) z.1=F z.2 z.1
        rw [←marked,hit _ (marked ▸ hz.1),marked]
        exact congrArg Prod.snd coord
      open_source:=op.preimage cp
      open_target:=op.prod isOpen_univ
      continuousOn_toFun:=fun v hv=>(cp.continuousAt.prodMk (keyC v hv)).continuousWithinAt
      continuousOn_invFun:=fun z hz=>(liftC z hz.1).continuousWithinAt
      baseSet:=U
      open_baseSet:=op
      source_eq:=rfl
      target_eq:=rfl
      proj_toFun:=fun _ _=>rfl }
  exact ⟨inferInstance,chart,xu⟩

/-- On the exterior half-plane any covering projection gives a based global
section. The section follows every continuous lift of every based path. -/
theorem based_cover_section {r : ℝ} {E : Type*} [TopologicalSpace E] (p : E → Domain r)
    (cover : IsCoveringMap p) (b : Domain r) (e : E) (start : p e=b) :
    ∃ S : C(Domain r,E), S b=e ∧ (∀ x,p (S x)=x) ∧
      ∀ (γ : C(I,Domain r)) (L : C(I,E)),γ 0=b → L 0=e →
        (∀ v,p (L v)=γ v) → ∀ v,L v=S (γ v) := by
  apply section_of_straight_lifts p cover.isLocalHomeomorph cover.isSeparatedMap b e start
  intro x
  let γ : C(I,Domain r):=⟨fun u=>straight b u x,(straight_continuous b).comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨L,tracks,first⟩:=cover.exists_path_lifts γ e ((straight_start b x).trans start.symm)
  exact ⟨L,first,congrFun tracks⟩

end
end Ericksen.Plane.ScrewExterior
