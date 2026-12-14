import Ericksen.PolarPhasePatchLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A sequence of unit readings at moving interior labels leaves a unit
reading in the limit. Uniform convergence is required only on one closed ball. -/
theorem phase_moving_unit {v : ℕ→P→P} {w : P→P} {p : P} {r : ℝ} {mark : ℕ→P}
    (rpos : 0<r) (cv : TendstoUniformlyOn v w atTop (closedBall p r))
    (cont : ContinuousAt w p) (move : Tendsto mark atTop (𝓝 p))
    (unit : ∀ n,‖v n (mark n)‖=1) : ‖w p‖=1 := by
  have inside : Tendsto mark atTop (𝓝[closedBall p r] p):=by
    rwa [nhdsWithin_eq_nhds.mpr (closedBall_mem_nhds _ rpos)]
  exact tendsto_nhds_unique (cv.tendsto_comp cont.continuousWithinAt inside).norm
    (tendsto_const_nhds.congr (fun n=>(unit n).symm))

/-- The archived polar compactness statement: one subsequence works on
every compact set of the lifted disk and preserves the moving unit mark. -/
theorem polar_normalized_phase_compactness (b : ℝ) (v : ℕ→P→P) (o : P) (mark : ℕ→P)
    (inside : o∈poleLogDisk b) (move : Tendsto mark atTop (𝓝 o))
    (unit : ∀ n,‖v n (mark n)‖=1)
    (bd : ∀ x∈poleLogDisk b,∃ r>0,closedBall x r⊆poleLogDisk b ∧
      ∃ (A : ℝ) (K : NNReal),∀ᶠ n in atTop,JetBounds (v n) x r A K) :
    ∃ (φ : ℕ→ℕ) (V : P→P),StrictMono φ ∧ ‖V o‖=1 ∧
      (∀ x∈poleLogDisk b,ContDiffAt ℝ 2 V x) ∧
      ∀ K : Set P,IsCompact K → K⊆poleLogDisk b → C2Converges (fun n=>v (φ n)) V K := by
  obtain ⟨φ,V,inc,sm,conv⟩:=phase_open_compactness _ ⟨o,inside⟩ v bd
  obtain ⟨r,pr,sub,_⟩:=bd o inside
  exact ⟨φ,V,inc,phase_moving_unit pr (conv _ (isCompact_closedBall o r) sub).value
    (sm o inside).continuousAt (move.comp inc.tendsto_atTop) (fun n=>unit (φ n)),sm,conv⟩

end
end Ericksen.Plane.Dilation
