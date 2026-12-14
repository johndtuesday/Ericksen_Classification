import Ericksen.PolarFrozenPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Tail refinement of two sequences of indices. Every far enough diagonal
index occurs arbitrarily far out in the coarser sequence. -/
def phaseTailRefines (δ σ : ℕ→ℕ) : Prop :=
  ∀ N : ℕ,∀ᶠ n in atTop,∃ m≥N,δ n=σ m

/-- Uniform convergence on a patch passes through a tail refinement, including
a diagonal which is not globally a subsequence of any given later row. -/
theorem phase_uniform_refine {X E : Type*} [PseudoMetricSpace E] {v : ℕ→X→E}
    {g : X→E} {S : Set X} {δ σ : ℕ→ℕ} (refine : phaseTailRefines δ σ)
    (conv : TendstoUniformlyOn (v ∘ σ) g atTop S) : TendstoUniformlyOn (v ∘ δ) g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at conv ⊢
  intro ε pe;obtain ⟨N,hN⟩:=eventually_atTop.mp (conv ε pe)
  filter_upwards [refine N] with n hn
  obtain ⟨m,hm,eq⟩:=hn
  exact fun x hx=>by simpa only [Function.comp_apply,eq] using hN m hm x hx

/-- Countably many hereditary convergence requirements hold on a single
strictly increasing diagonal, provided each can be secured by further extraction. -/
theorem phase_patch_diagonal (P : ℕ→(ℕ→ℕ)→Prop)
    (chooseRow : ∀ k σ,StrictMono σ → ∃ θ : ℕ→ℕ,StrictMono θ ∧ P k (σ ∘ θ))
    (keep : ∀ k δ σ,phaseTailRefines δ σ → P k σ → P k δ) :
    ∃ δ : ℕ→ℕ,StrictMono δ ∧ ∀ k,P k δ := by
  classical
  let S:= {s : ℕ→ℕ // StrictMono s}
  choose θ mono prop using fun k (s : S)=>chooseRow k s.val s.property
  let row : ℕ→S:=Nat.rec ⟨id,strictMono_id⟩ (fun k s=>⟨s.val ∘ θ k s,s.property.comp (mono k s)⟩)
  let δ:=fun n=>(row n).val n
  have step (i n) : (row (i+1)).val n=(row i).val (θ i (row i) n):=rfl
  have nested (k : ℕ) : ∀ j n,∃ m≥n,(row (k+j)).val n=(row k).val m:=by
    intro j;induction j with
    | zero => intro n;exact ⟨n,le_rfl,rfl⟩
    | succ j ih =>
      intro n;let m:=θ (k+j) (row (k+j)) n
      obtain ⟨p,hp,eq⟩:=ih m
      exact ⟨p,((mono (k+j) (row (k+j))).id_le n).trans hp,eq⟩
  refine ⟨δ,strictMono_nat_of_lt_succ (fun n=>(row n).property (lt_of_lt_of_le (Nat.lt_succ_self n) ((mono n (row n)).id_le (n+1)))),?_⟩
  intro k;apply keep k δ (row (k+1)).val _ (prop k (row k))
  intro N;filter_upwards [eventually_ge_atTop (max (k+1) N)] with n hn
  obtain ⟨m,hm,eq⟩:=nested (k+1) (n-(k+1)) n
  exact ⟨m,((le_max_right ..).trans hn).trans hm,by simpa [δ,Nat.add_sub_of_le ((le_max_left ..).trans hn)] using eq⟩

end
end Ericksen.Plane.Dilation
