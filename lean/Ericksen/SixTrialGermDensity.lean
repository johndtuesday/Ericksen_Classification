import Ericksen.RegularPhysicalForceProfiles

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- On a constant-invariant neighborhood, the first two pressures supply
a pressure for any elastic law by a constant linear combination. -/
theorem constant_invariant_trial_pressure {c : Chart} {z : V} (hz : z ∈ c.target) {v : Pair}
    (fixed : ∀ᶠ y in 𝓝 z, tracePair (spatialB c y) = v) {p q : V → ℝ}
    (pos : pressureBalances (elastic c (sixTrialEnergy 0)) p z)
    (neg : pressureBalances (elastic c (sixTrialEnergy 1)) q z) (W : Pair → ℝ) :
    ∃ P : V → ℝ, pressureBalances (elastic c W) P z := by
  let a := fun (i : Fin 2) => fderiv ℝ W v (basisVector i)
  let T := fun (i : Fin 2) => elastic c (sixTrialEnergy (i.castLE (by decide : 2 ≤ 6)))
  let P : Fin 2 → V → ℝ := ![p,q]
  have reg : ∀ᶠ y in 𝓝 z, ∀ i k j, DifferentiableAt ℝ (fun x => T i x k j) y :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hz) fun y hy i k j =>
      (trial_stress_entries_smooth c _ hy k j).differentiableAt (by simp)
  have law := combine_pressure_germs T P a reg (by intro i; fin_cases i; exact pos; exact neg)
  refine ⟨_,pressure_of_stress_germ ?_ law⟩
  filter_upwards [fixed] with y eq
  ext i k
  simp [T,a,Fin.sum_univ_two,linear_trial_tensors c y,elastic,eq,six_trial_directional,
    sixTrialWeights,basisVector,Matrix.sub_apply]; ring

/-- Every nonempty spatial ball with a common six-pressure system and
unit determinant contains either a constant-invariant germ or a regular
germ with the complete force profiles. This includes balls about critical
points and changes of spectral multiplicity. -/
theorem six_trial_dense_germs {c : Chart} {o : V} {r : ℝ} (pos : 0 < r)
    (target : Metric.ball o r ⊆ c.target) (vol : ∀ y ∈ Metric.ball o r, (spatialB c y).det = 1)
    {p : Fin 6 → V → ℝ} (bal : ∀ y ∈ Metric.ball o r, ∀ i, pressureBalances (elastic c (sixTrialEnergy i)) (p i) y) :
    ∃ z ∈ Metric.ball o r, (∃ v : Pair, ∀ᶠ y in 𝓝 z, tracePair (spatialB c y) = v) ∨
      ∃ j : Fin 2, physicalForceProfileGerm c j z := by
  by_cases const : ∀ y ∈ Metric.ball o r, tracePair (spatialB c y) = tracePair (spatialB c o)
  · exact ⟨o, Metric.mem_ball_self pos, Or.inl ⟨_, Filter.mem_of_superset (Metric.ball_mem_nhds o pos) const⟩⟩
  push_neg at const
  obtain ⟨a,ha,neq⟩ := const
  obtain ⟨j,x,s,ps,sub,reg,disc⟩ := physical_regular_invariant_ball c Metric.isOpen_ball
    (convex_ball o r).isPreconnected target ha (Metric.mem_ball_self pos) neq
  have ball : regularSixTestBall c x s :=
    ⟨ps,sub.trans target,fun y hy => vol y (sub hy),⟨p,fun y hy => bal y (sub hy)⟩,⟨j,reg⟩,disc⟩
  obtain ⟨k,h⟩ := six_test_joint_force_profiles ball
  exact ⟨x,sub (Metric.mem_ball_self ps),Or.inr ⟨k,h x (Metric.mem_ball_self ps)⟩⟩

end
end Ericksen.Variable
