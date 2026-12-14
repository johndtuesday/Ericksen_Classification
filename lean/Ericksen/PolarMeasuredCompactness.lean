import Ericksen.PolarFluxLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Third jets on a tail give a further convergent subsequence of any
increasing sequence of original indices, on the concentric half ball. -/
theorem phase_jet_tail_extract (v : ℕ→P→P) {p : P} {R : ℝ} (pr : 0<R) (N : ℕ)
    (j : UniformJets 3 (ball p R) (fun n=>v (n+N))) (σ : ℕ→ℕ) (ms : StrictMono σ) :
    ∃ θ : ℕ→ℕ,StrictMono θ ∧ ∃ g : P→P,(∀ x∈ball p (R/2),ContDiffAt ℝ 2 g x) ∧
      C2Converges (v ∘ (σ ∘ θ)) g (ball p (R/2)) := by
  have big n : N≤σ (n+N):=(Nat.le_add_left N n).trans (ms.id_le _)
  have jets : UniformJets 3 (ball p R) (fun n=>v (σ (n+N))):=by
    simpa only [Nat.sub_add_cancel (big _)] using j.reindex (fun n=>σ (n+N)-N)
  obtain ⟨φ,inc,g,sm,cv⟩:=proper_compact_phase pr jets
  exact ⟨fun n=>φ n+N,fun _ _ h=>Nat.add_lt_add_right (inc h) N,g,sm,cv⟩

/-- One global subsequence of the physical-amplitude normalization has
a C² limit from local measured equations and raw coefficient bounds. -/
theorem polar_measured_compactness {U raw ε A a₀ c₀} (nonempty : U.Nonempty)
    (cover : PolarMeasuredCover U raw ε A a₀ c₀) (pa : ∀ n,0<A n) (pe : ∀ n,0<ε n)
    (scale : BddAbove (range (fun n=>ε n/A n))) (nd : normal a₀ c₀≠0) (det : discr (normal a₀ c₀)≠0) :
    ∃ (φ : ℕ→ℕ) (V : P→P),StrictMono φ ∧ (∀ x∈U,ContDiffAt ℝ 2 V x) ∧
      ∀ K : Set P,IsCompact K → K⊆U → C2Converges (fun n y=>(A (φ n))⁻¹ • raw (φ n) y) V K := by
  let v:=fun n y=>(A n)⁻¹ • raw n y
  have localJets (p : U) : ∃ R>0,∃ J : ℕ,UniformJets 3 (ball p.val R) (fun n=>v (n+J)):=by
    obtain ⟨R,pr,_,N,a,c,F,rows,bd⟩:=cover p p.property
    have sc : BddAbove (range (fun n=>ε (n+N)/A (n+N))):=scale.mono (by rintro _ ⟨n,rfl⟩;exact mem_range_self _)
    obtain ⟨H,j⟩:=polar_amplitude_jets pr rows (fun n=>A (n+N)) (fun _=>pa _) (fun _=>pe _) sc nd det bd
    exact ⟨R,pr,H+N,by simpa only [Nat.add_assoc,v] using j 3⟩
  choose R pr N j using localJets
  exact phase_ball_cover_compactness U nonempty v (fun x=>R x/2) (fun x=>half_pos (pr x))
    (fun x=>phase_jet_tail_extract v (pr x) (N x) (j x))

/-- A positive lower bound for a moving mark passes through compact-set
convergence. A norm comparison at the mark therefore suffices. -/
theorem polar_moving_lower_bound {U : Set P} (op : IsOpen U) {o : P} (inside : o∈U)
    {v : ℕ→P→P} {V : P→P} {mark : ℕ→P} {φ : ℕ→ℕ} (inc : StrictMono φ)
    (move : Tendsto mark atTop (𝓝 o)) (cont : ContinuousAt V o)
    (conv : ∀ K : Set P,IsCompact K → K⊆U → C2Converges (v ∘ φ) V K)
    {m : ℝ} (bd : ∀ᶠ n in atTop,m≤‖v n (mark n)‖) : m≤‖V o‖ := by
  obtain ⟨r,pr,sub⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds inside)
  have within : Tendsto (mark ∘ φ) atTop (𝓝[closedBall o r] o):=by
    rw [nhdsWithin_eq_nhds.mpr (closedBall_mem_nhds o pr)];exact move.comp inc.tendsto_atTop
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((conv _ (isCompact_closedBall o r) sub).value.tendsto_comp cont.continuousWithinAt within).norm
  exact inc.tendsto_atTop.eventually bd

end
end Ericksen.Plane.Dilation
