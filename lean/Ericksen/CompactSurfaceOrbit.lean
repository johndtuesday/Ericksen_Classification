import Ericksen.TangentSurfaceChart

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- Every action on a nonempty compact space admits a minimal nonempty
closed invariant subset. Intersection invariance uses only the maps. -/
theorem minimal_closed_invariant {X G : Type} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [Group G] [MulAction G X] :
    ∃ M : Set X,M.Nonempty ∧ IsClosed M ∧ (∀ g : G,MapsTo (g • ·) M M) ∧
      ∀ B : Set X,B⊆M → B.Nonempty → IsClosed B → (∀ g : G,MapsTo (g • ·) B B) → B=M := by
  let S:={M : Set X | M.Nonempty ∧ IsClosed M ∧ ∀ g : G,MapsTo (g • ·) M M}
  have top : univ∈S := ⟨univ_nonempty,isClosed_univ,fun _ _ _=>mem_univ _⟩
  obtain ⟨M,_,minimal⟩:=zorn_superset_nonempty S (fun c inc chain nonempty=>by
    letI : Nonempty c:=nonempty.to_subtype
    let fam:=fun i : c=>i.val
    have dir : Directed (· ⊇ ·) fam := by
      rintro ⟨i,hi⟩ ⟨j,hj⟩
      rcases chain.total hi hj with ij|ji
      · exact ⟨⟨i,hi⟩,Subset.rfl,ij⟩
      · exact ⟨⟨j,hj⟩,ji,Subset.rfl⟩
    refine ⟨⋂ i,fam i,⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed fam dir
      (fun i=>(inc i.2).1) (fun i=>(inc i.2).2.1.isCompact) (fun i=>(inc i.2).2.1),
      isClosed_iInter (fun i=>(inc i.2).2.1),?_⟩,fun i hi=>iInter_subset fam ⟨i,hi⟩⟩
    intro g x hx; apply mem_iInter.mpr; intro i
    exact (inc i.2).2.2 g (mem_iInter.mp hx i)) univ top
  exact ⟨M,minimal.prop.1,minimal.prop.2.1,minimal.prop.2.2,
    fun _ sub ne closed inv=>minimal.eq_of_le ⟨ne,closed,inv⟩ sub⟩

/-- A single relative orbit neighborhood forces a minimal closed
invariant set to be a whole orbit. Group maps need only be continuous
on the given action space. -/
theorem minimal_set_is_orbit {X G : Type} [TopologicalSpace X] [Group G]
    [MulAction G X] [ContinuousConstSMul G X] (M : Set X) (closed : IsClosed M)
    (inv : ∀ g : G,MapsTo (g • ·) M M)
    (minimal : ∀ B : Set X,B⊆M → B.Nonempty → IsClosed B → (∀ g : G,MapsTo (g • ·) B B) → B=M)
    (x : X) (hx : x∈M) (patch : MulAction.orbit G x∈𝓝[M] x) : MulAction.orbit G x=M := by
  classical
  let O:=MulAction.orbit G x
  have sub : O⊆M := by rintro _ ⟨g,rfl⟩; exact inv g hx
  have around (y) (hy : y∈O) : O∈𝓝[M] y := by
    obtain ⟨g,rfl⟩:=hy
    have pull : Tendsto (fun z : X=>g⁻¹ • z) (𝓝[M] (g • x)) (𝓝[M] x) := by
      have cont : ContinuousWithinAt (fun z : X=>g⁻¹ • z) M (g • x) :=
        (continuous_const_smul _).continuousWithinAt
      simpa using cont.tendsto_nhdsWithin (inv g⁻¹)
    filter_upwards [pull patch] with z hz
    simpa using MulAction.mem_orbit_of_mem_orbit g hz
  have closedDiff : IsClosed (M \ O) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    by_cases ym : y∈M
    · have yo : y∈O := Classical.byContradiction (fun h=>hy ⟨ym,h⟩)
      obtain ⟨U,un,us⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (around y yo)
      filter_upwards [un] with z uz bad
      exact bad.2 (us ⟨uz,bad.1⟩)
    · filter_upwards [closed.isOpen_compl.mem_nhds ym] with z hz bad
      exact hz bad.1
  apply le_antisymm sub
  intro y ym
  apply Classical.byContradiction
  intro outside
  have equal:=minimal (M \ O) diff_subset ⟨y,ym,outside⟩ closedDiff (fun g z hz=>by
    refine ⟨inv g hz.1,fun bad=>hz.2 ?_⟩
    simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ bad)
  exact (show x∈M \ O by rw [equal]; exact hx).2 (MulAction.mem_orbit_self x)

/-- On a nonempty compact real set of complex closure dimension at most
two, locally rank-two orbit charts through every point yield a compact
orbit. The group acts on the compact set itself. -/
theorem compact_orbit_of_surface_charts (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (compact : IsCompact K) (G : Type) [Group G] [MulAction G K] [ContinuousConstSMul G K]
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K))≤2)
    (charts : ∀ x : K,∃ (F : (Fin 2 → ℝ) → AugmentedIndex → ℝ) (D : (Fin 2 → ℝ) →L[ℝ] (AugmentedIndex → ℝ)),
      F 0=x.val ∧ HasStrictFDerivAt F D 0 ∧ Function.Injective D ∧
      ∀ᶠ t in 𝓝 0,∃ g : G,F t=(g • x).val) :
    ∃ x : K,IsCompact (MulAction.orbit G x) := by
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp compact
  letI : Nonempty K:=ne.to_subtype
  obtain ⟨M,mne,closed,inv,minimal⟩:=minimal_closed_invariant (X:=K) (G:=G)
  let S:=Subtype.val '' M
  have incl : vanishingIdeal (complexImage K)≤vanishingIdeal (complexImage S) := by
    intro p hp; rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩; exact hp _ ⟨z.val,z.property,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,dim⟩:=exists_small_real_tangent S (mne.image _) ((ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)).trans bound)
  obtain ⟨F,D,base,hd,inj,orbit⟩:=charts x
  have inside : ∀ᶠ t in 𝓝 0,F t∈S := orbit.mono (fun t ⟨g,eq⟩=>⟨g • x,inv g hx,eq.symm⟩)
  let W:={t | ∃ g : G,F t=(g • x).val}
  have patch:=surface_chart_relative_neighborhood S F 0 D hd inj inside (base ▸ dim) W orbit
  rw [base,←Topology.IsEmbedding.subtypeVal.map_nhdsWithin_eq M x] at patch
  have relative : MulAction.orbit G x∈𝓝[M] x := by
    filter_upwards [show Subtype.val ⁻¹' (F '' W)∈𝓝[M] x from patch] with y hy
    obtain ⟨t,⟨g,eq⟩,same⟩:=hy
    exact ⟨g,Subtype.ext (eq.symm.trans same)⟩
  exact ⟨x,(minimal_set_is_orbit M closed inv minimal x hx relative) ▸ closed.isCompact⟩

end
end Ericksen.Plane
