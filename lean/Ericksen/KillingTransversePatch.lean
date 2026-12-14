import Ericksen.PhysicalKillingTangency
namespace Ericksen.OneTwist
open Filter Topology Set Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- For a componentwise affine germ with no identically zero component,
all three components are simultaneously nonzero on a relatively dense
open subset of one neighborhood. A single diagonal line avoids all zeros. -/
theorem affine_transversality_patch (o a : V) (X : V → V)
    (affine : ∀ᶠ y in 𝓝 o,∀ i,X y i=X o i+a i*(y i-o i))
    (nontrivial : ∀ i,X o i≠0 ∨ a i≠0) :
    ∃ O S : Set V,IsOpen O ∧ o∈O ∧ IsOpen S ∧ S⊆O ∧ O⊆closure S ∧
      ∀ y∈O,(y∈S ↔ ∀ i,X y i≠0) := by
  let f := fun (i : Fin 3) (y : V)=>X o i+a i*(y i-o i)
  have ct (i) : Continuous (f i) := by dsimp [f];fun_prop
  obtain ⟨O,eq,op,inside⟩:=mem_nhds_iff.mp affine
  let S:=O ∩ ⋂ i,{y | f i y≠0}
  refine ⟨O,S,op,inside,op.inter (isOpen_iInter_of_finite fun i=>isOpen_ne_fun (ct i) continuous_const),
    inter_subset_left,?_,?_⟩
  · intro y hy
    let line := fun (t : ℝ) (i : Fin 3)=>y i+t
    have tends : Tendsto line (𝓝[≠] (0:ℝ)) (𝓝 y) := by
      have hc : Continuous line := by dsimp [line];fun_prop
      have h : Tendsto line (𝓝[≠] (0:ℝ)) (𝓝 (line 0)) :=
        (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [line] using h
    have each (i) : ∀ᶠ t in 𝓝[≠] (0:ℝ),f i (line t)≠0 := by
      by_cases here : f i y=0
      · have slope : a i≠0 := by
          intro dead
          exact (nontrivial i).resolve_right (not_not_intro dead) (by simpa [f,dead] using here)
        filter_upwards [show ∀ᶠ t in 𝓝[≠] (0:ℝ),t≠0 from self_mem_nhdsWithin] with t ht
        have val : f i (line t)=f i y+a i*t := by dsimp [f,line];ring
        rw [val,here,zero_add];exact mul_ne_zero slope ht
      · exact tends.eventually ((ct i).continuousAt.eventually_ne here)
    apply mem_closure_of_tendsto tends
    filter_upwards [tends.eventually (op.mem_nhds hy),Filter.eventually_all.mpr each] with t ho all
    exact ⟨ho,mem_iInter.mpr all⟩
  · intro y hy
    change (y∈O ∧ y∈⋂ i,{t | f i t≠0}) ↔ _
    simp only [hy,true_and,mem_iInter,mem_setOf_eq]
    exact forall_congr' fun i=>by rw [eq hy i]

/-- On the ordered fully coupled physical Killing germ, every neighborhood
contains points of simultaneous transversality. In fact these points form a
dense open subset of a neighborhood of the mark. -/
theorem physical_killing_transverse_patch {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (live : X F.base.coords≠0) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ∃ O S : Set V,IsOpen O ∧ F.base.coords∈O ∧ IsOpen S ∧ S⊆O ∧ O⊆closure S ∧
      ∀ y∈O,(y∈S ↔ ∀ i,X y i≠0) := by
  have affine:=physical_common_field_affine inj net law
  apply affine_transversality_patch _ _ X affine
  intro i
  by_contra! zero
  apply physical_killing_tangency_exclusion pos inj lo hi net law live coupled i
  filter_upwards [affine] with y h
  simpa [zero.1,zero.2] using h i
end
end Ericksen.OneTwist
