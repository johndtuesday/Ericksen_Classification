import Ericksen.MaterialSweepWindows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility
open scoped unitInterval

/-- A finite chain stores a real analytic placement on each open continuation
window, agreement on all old circle germs, and physical realization throughout
that window. Every loop of the intervening time interval lies in this window. -/
inductive MaterialSweepChain (d : V) {c : MaterialCircleBand} (S : MaterialLoopSweep c)
    (τ : ℕ → I) (start : V → V) : ℕ → (V → V) → Prop where
  | initial : MaterialSweepChain d S τ start 0 start
  | step {i H K U} : MaterialSweepChain d S τ start i H → IsOpen U → AnalyticOnNhd ℝ K U →
      (∀ x∈range (S.loop (τ i)).point,K =ᶠ[𝓝 x] H) →
      (∀ x∈U,(jac K x).det=1 ∧ materialRealizedAt d c K x) →
      (∀ u∈Icc (τ i) (τ (i+1)),range (S.loop u).point⊆U) →
      MaterialSweepChain d S τ start (i+1) K

/-- Any continuous compact sweep as above admits a finite chain from its
attained initial loop. Lean chooses the time subdivision; all terminal
marks have actual matched frames with the original slopes. -/
theorem material_finite_sweep {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c} (S : MaterialLoopSweep c) (start : V → V)
    (seed : ∀ x∈range (S.loop 0).point,materialRealizedAt d c start x) :
    ∃ (τ : ℕ → I) (N : ℕ) (H : V → V), τ 0=0 ∧ Monotone τ ∧ τ N=1 ∧
      MaterialSweepChain d S τ start N H ∧ ∀ x∈range (S.loop 1).point,materialRealizedAt d c H x := by
  obtain ⟨δ,pδ,ext⟩ := material_sweep_step pos inj S
  let τ := Set.Icc.addNSMul (a:=(0:ℝ)) (b:=1) zero_le_one (δ/2)
  have zero : τ 0=0 := Subtype.ext (Set.Icc.addNSMul_zero ..)
  have mono : Monotone τ := Set.Icc.monotone_addNSMul _ (half_pos pδ).le
  obtain ⟨N,stop⟩ := Set.Icc.addNSMul_eq_right (a:=(0:ℝ)) (b:=1) zero_le_one (half_pos pδ)
  have last : τ N=1 := Subtype.ext (stop N le_rfl)
  have all (i : ℕ) : ∃ H,MaterialSweepChain d S τ start i H ∧
      ∀ x∈range (S.loop (τ i)).point,materialRealizedAt d c H x := by
    induction i with
    | zero => exact ⟨start,.initial,zero.symm ▸ seed⟩
    | succ i ih =>
      obtain ⟨H,chain,actual⟩ := ih
      obtain ⟨U,K,op,an,ag,real,near⟩ := ext (τ i) H actual
      have piece (u) (hu : u∈Icc (τ i) (τ (i+1))) := near u (show dist (τ i) u<δ by
        rw [dist_comm]; exact (Set.Icc.abs_sub_addNSMul_le _ (half_pos pδ).le i hu).trans_lt (half_lt_self pδ))
      exact ⟨K,.step chain op an ag real piece,fun y hy=>(real y (piece _ ⟨mono (Nat.le_succ _),le_rfl⟩ hy)).2⟩
  obtain ⟨H,history,finish⟩ := all N
  exact ⟨τ,N,H,zero,mono,last,history,last ▸ finish⟩

end
end Ericksen.Plane.Dilation
