import Ericksen.PolarPhaseDiagonal

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- All three components of a C² convergence statement persist on an index refinement. -/
theorem phase_C2_refine {v : ℕ→P→P} {g : P→P} {S : Set P} {δ σ : ℕ→ℕ}
    (r : phaseTailRefines δ σ) (h : C2Converges (v ∘ σ) g S) : C2Converges (v ∘ δ) g S :=
  ⟨phase_uniform_refine r h.value,phase_uniform_refine (v:=fun n=>Phase.D (v n)) r h.first,
    phase_uniform_refine (v:=fun n=>Phase.DD (v n)) r h.second⟩

/-- Each local compactness proof discards only its own finite initial segment.
Any previously chosen subsequence can still be refined. -/
theorem phase_patch_extract (v : ℕ→P→P) (p : P) {r A : ℝ} (pr : 0<r) (K : NNReal)
    (bd : ∀ᶠ n in atTop,JetBounds (v n) p r A K) (σ : ℕ→ℕ) (ms : StrictMono σ) :
    ∃ θ : ℕ→ℕ,StrictMono θ ∧ ∃ g : P→P,(∀ x∈ball p r,ContDiffAt ℝ 2 g x) ∧
      C2Converges (v ∘ (σ ∘ θ)) g (ball p r) := by
  obtain ⟨N,tail⟩:=eventually_atTop.mp (ms.tendsto_atTop.eventually bd)
  obtain ⟨φ,mφ,g,sm,cv⟩:=compact_C2 (fun n=>v (σ (n+N))) p r A pr K (fun n=>tail _ (Nat.le_add_left ..))
  exact ⟨fun n=>φ n+N,fun _ _ h=>Nat.add_lt_add_right (mφ h) N,g,sm,cv⟩

/-- All local limits agree with the pointwise limit in a neighborhood of every
overlap point; hence both derivatives glue as well as the values. -/
theorem phase_patch_glue (v : ℕ→P→P) (U : ℕ→Set P) (op : ∀ i,IsOpen (U i))
    (loc : ∀ i,∃ g : P→P,(∀ x∈U i,ContDiffAt ℝ 2 g x) ∧ C2Converges v g (U i)) :
    ∃ g : P→P,(∀ x∈⋃ i,U i,ContDiffAt ℝ 2 g x) ∧
      ∀ K : Set P,IsCompact K → K⊆⋃ i,U i → C2Converges v g K := by
  classical
  let g:=fun x=>limUnder atTop (fun n=>v n x)
  choose f regular conv using loc
  have eq (i x) (hx : x∈U i) : g x=f i x:=(conv i).value.tendsto_at hx |>.limUnder_eq
  have near (i x) (hx : x∈U i) : g =ᶠ[𝓝 x] f i:=
    Filter.mem_of_superset ((op i).mem_nhds hx) (fun y hy=>eq i y hy)
  have cv (i) : C2Converges v g (U i):=by
    refine ⟨(conv i).value.congr_right (fun x hx=>(eq i x hx).symm),
      (conv i).first.congr_right (fun x hx=>(near i x hx).symm.fderiv_eq),?_⟩
    exact (conv i).second.congr_right (fun x hx=>((near i x hx).symm.fderiv (𝕜:=ℝ)).fderiv_eq)
  have joined {E : Type} [UniformSpace E] (w : ℕ→P→E) (h : P→E)
      (u : ∀ i,TendstoUniformlyOn w h atTop (U i)) {K : Set P} (cp : IsCompact K) (sub : K⊆⋃ i,U i) :
      TendstoUniformlyOn w h atTop K:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cp).mp
        ((tendstoLocallyUniformlyOn_iUnion op (fun i=>(u i).tendstoLocallyUniformlyOn)).mono sub)
  refine ⟨g,?_,fun K cp sub=>⟨joined _ _ (fun i=>(cv i).value) cp sub,joined _ _ (fun i=>(cv i).first) cp sub,
      joined (fun n=>DD (v n)) (DD g) (fun i=>(cv i).second) cp sub⟩⟩
  intro x hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact (regular i x hi).congr_of_eventuallyEq (near i x hi)

/-- Local subsequence extraction on a ball about each point gives one
subsequence for the entire open cover and convergence on every compact subset. -/
theorem phase_ball_cover_compactness (U : Set P) (nonempty : U.Nonempty) (v : ℕ→P→P)
    (r : U→ℝ) (pr : ∀ x,0<r x)
    (extract : ∀ (x : U) (σ : ℕ→ℕ),StrictMono σ → ∃ θ : ℕ→ℕ,StrictMono θ ∧
      ∃ g : P→P,(∀ y∈ball x.val (r x),ContDiffAt ℝ 2 g y) ∧ C2Converges (v ∘ (σ ∘ θ)) g (ball x.val (r x))) :
    ∃ (φ : ℕ→ℕ) (g : P→P),StrictMono φ ∧ (∀ x∈U,ContDiffAt ℝ 2 g x) ∧
      ∀ K : Set P,IsCompact K → K⊆U → C2Converges (v ∘ φ) g K := by
  classical
  letI : Nonempty U:=nonempty.to_subtype
  have cv : U⊆⋃ x : U,ball x.val (r x):=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (pr _)⟩
  obtain ⟨index,cover⟩:= (show IsLindelof U from HereditarilyLindelof_LindelofSets U).indexed_countable_subcover _ (fun _=>isOpen_ball) cv
  let S:=fun i=>ball (index i).val (r (index i))
  let good (i : ℕ) (σ : ℕ→ℕ):=∃ g : P→P,(∀ x∈S i,ContDiffAt ℝ 2 g x) ∧ C2Converges (v ∘ σ) g (S i)
  obtain ⟨φ,mφ,allg⟩:=phase_patch_diagonal good (fun i σ ms=>extract (index i) σ ms)
    (fun _ _ _ ref ⟨g,sm,conv⟩=>⟨g,sm,phase_C2_refine ref conv⟩)
  obtain ⟨g,sm,comp⟩:=phase_patch_glue (v ∘ φ) S (fun _=>isOpen_ball) allg
  exact ⟨φ,g,mφ,fun x hx=>sm x (cover hx),fun K cp sub=>comp K cp (sub.trans cover)⟩

/-- Local eventual third-order bounds give simultaneous C² extraction on every
compact subset of a nonempty open planar set. The bounds may depend on the center. -/
theorem phase_open_compactness (U : Set P) (nonempty : U.Nonempty) (v : ℕ→P→P)
    (bd : ∀ x∈U,∃ r>0,closedBall x r⊆U ∧ ∃ (A : ℝ) (K : NNReal),∀ᶠ n in atTop,JetBounds (v n) x r A K) :
    ∃ (φ : ℕ→ℕ) (g : P→P),StrictMono φ ∧ (∀ x∈U,ContDiffAt ℝ 2 g x) ∧
      ∀ K : Set P,IsCompact K → K⊆U → C2Converges (v ∘ φ) g K := by
  classical
  letI : Nonempty U:=nonempty.to_subtype
  choose r pr inside A K jets using fun x : U=>bd x x.property
  exact phase_ball_cover_compactness U nonempty v r pr (fun x=>phase_patch_extract v x (pr x) (K x) (jets x))

end
end Ericksen.Plane.Dilation
