import Ericksen.PureRotationCover
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase
noncomputable section

/-- One nonzero off-diagonal work at a positive-speed Killing mark excludes
uniform ratios on its entire continued speed plane, even with zero middle charge. -/
theorem physical_killing_ratios_impossible {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L) (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) {i j : Fin 3} (ne : i≠j)
    (work : netSimilarityWork L X i j F.base.coords≠0) :
    let S:=workParameterPlane pos inj 0 (physicalWorkLift L X F.base.coords)
    ¬∃ ε>0,∀ p i j,ε≤(S p).2 i/(S p).2 j := by
  intro S
  rintro ⟨ε,he,rat⟩
  obtain ⟨A,B,ea,eb,met⟩:=physical_global_developments pos inj net law initial
  obtain ⟨r,s,spin,vert⟩:=developed_killing_spin_at_work inj net law ne work A B (fun z=>(met z).1)
    (fun z=>(met z).2.1) ea eb
  have positive:=physical_work_plane_positive pos inj net law initial
  have zero {g : Generator 0} (hs : g.spin=0) : g.rotation=0:=by
    apply ContinuousLinearMap.ext;intro x;simp [g.rotation_eq_cross,hs]
  rcases spin with hr|hs
  · exact hr (zero (uniform_killing_spin_zero S _ A r positive (fun _=>zero_lt_one) he rat
      (fun z=>(met z).1) (fun z u v=>((met z).2.2 u v).1) (fun z=>(vert z).1)))
  · exact hs (zero (uniform_killing_spin_zero S _ B s positive (fun i=>inv_pos.mpr (pos i)) he rat
      (fun z=>(met z).2.1) (fun z u v=>((met z).2.2 u v).2) (fun z=>(vert z).2)))

/-- Both normalized rates force failure of uniform speed ratios in the
physical cover. A single nonzero work suffices and no ordering is required. -/
theorem physical_similarity_ratios_impossible {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) {i j : Fin 3} (ne : i≠j)
    (work : netSimilarityWork L X i j F.base.coords≠0) :
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
    ¬∃ ε>0,∀ p i j,ε≤(S p).2 i/(S p).2 j := by
  rcases rate with rfl|rfl
  · exact physical_killing_ratios_impossible pos inj net law initial ne work
  · obtain ⟨A,_,_,_,quot,_,met⟩:=physical_proper_cover_quotients pos inj net law initial
    exact proper_cover_ratios_impossible _ _ A (physical_work_plane_positive pos inj net law initial)
      (fun _=>zero_lt_one) (fun z=>(met z).1) (fun z u v=>((met z).2.2 u v).1) quot
end
end Ericksen.OneTwist
