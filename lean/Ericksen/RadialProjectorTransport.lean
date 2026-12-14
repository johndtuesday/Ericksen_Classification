import Ericksen.SphereDirectorSignLift

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Metric

/-- A change of operator by less than one cannot annihilate a nonzero
vector fixed by the old operator. -/
theorem nearby_operator_keeps_vector (A B : V →L[ℝ] V) (near : dist A B<1) {v : V}
    (nv : v≠0) (fixed : A v=v) : B v≠0 := by
  intro killed
  have est:=(A-B).le_opNorm v
  rw [ContinuousLinearMap.sub_apply,fixed,killed,sub_zero] at est
  have strict:=mul_lt_mul_of_pos_right (show ‖A-B‖<1 from near) (norm_pos_iff.mpr nv)
  linarith only [strict,est]

/-- A fixed number of equal radial steps works for every radius vector
of the closed unit disk for an operator-norm-continuous family. -/
theorem uniform_radial_projector_steps (F : ℂ → (V →L[ℝ] V))
    (reg : ContinuousOn F (closedBall 0 1)) :
    ∃ N : ℕ,0<N ∧ ∀ i : ℕ,i<N → ∀ z : ℂ,‖z‖≤1 →
      dist (F (((i:ℝ)/N) • z)) (F ((((i+1:ℕ):ℝ)/N) • z))<1 := by
  have uniform:= (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous reg
  obtain ⟨δ,pos,close⟩:=Metric.uniformContinuousOn_iff.mp uniform 1 zero_lt_one
  obtain ⟨n,small⟩:=exists_nat_one_div_lt pos
  let N:=n+1
  have hN : 0<(N:ℝ):=by dsimp [N];positivity
  have step : 1/(N:ℝ)<δ:=by simpa [N] using small
  refine ⟨N,Nat.succ_pos _,fun i hi z hz=>?_⟩
  have inside (j : ℕ) (hj : j≤N) : ((j:ℝ)/N) • z∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j:ℝ)/N)]
    exact mul_le_one₀ ((div_le_one hN).mpr (by exact_mod_cast hj)) (norm_nonneg _) hz
  apply close _ (inside i hi.le) _ (inside (i+1) hi)
  rw [dist_comm,dist_eq_norm,←sub_smul,show ((i+1:ℕ):ℝ)/N-(i:ℝ)/N=1/N by push_cast;ring,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/(N:ℝ))]
  exact (mul_le_of_le_one_right (by positivity) hz).trans_lt step

/-- Ordered projections along a radius, beginning with a single vector
at the center. No eigenvector signs are chosen along the radius. -/
def radialProjectionWalk (F : ℂ → (V →L[ℝ] V)) (N : ℕ) (v : V) : ℕ → ℂ → V
  | 0 => fun _=>v
  | i+1 => fun z=>F ((((i+1:ℕ):ℝ)/N) • z) (radialProjectionWalk F N v i z)

/-- A continuous family of idempotents on a closed complex disk admits
a continuous nonzero fixed vector field if its center has a nonzero
fixed vector. No constant-rank or differentiability assumption is needed. -/
theorem disk_projector_section (F : ℂ → (V →L[ℝ] V)) (reg : ContinuousOn F (closedBall 0 1))
    (idem : ∀ z : ℂ,‖z‖≤1 → ∀ u,F z (F z u)=F z u)
    (v : V) (non : v≠0) (fixed : F 0 v=v) :
    ∃ u : ℂ → V,ContinuousOn u (closedBall 0 1) ∧
      ∀ z : ℂ,‖z‖≤1 → u z≠0 ∧ F z (u z)=u z := by
  obtain ⟨N,pos,steps⟩:=uniform_radial_projector_steps F reg
  let W:=radialProjectionWalk F N v
  have hN : 0<(N:ℝ):=by exact_mod_cast pos
  have inside (j : ℕ) (bound : j≤N) (z : ℂ) (hz : z∈closedBall 0 1) :
      ((j:ℝ)/N) • z∈closedBall (0:ℂ) 1:=by
    simp only [mem_closedBall,dist_zero_right] at hz ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j:ℝ)/N)]
    exact mul_le_one₀ ((div_le_one hN).mpr (by exact_mod_cast bound)) (norm_nonneg _) hz
  have walk (j : ℕ) (bound : j≤N) : ContinuousOn (W j) (closedBall 0 1) ∧
      ∀ z : ℂ,‖z‖≤1 → W j z≠0 ∧ F (((j:ℝ)/N) • z) (W j z)=W j z := by
    induction j with
    | zero => exact ⟨continuousOn_const,fun z _=>⟨non,by simpa [W,radialProjectionWalk] using fixed⟩⟩
    | succ j ih =>
      obtain ⟨cw,prev⟩:=ih (Nat.le_of_succ_le bound)
      have cF:=reg.comp (continuous_const.smul continuous_id).continuousOn (inside (j+1) bound)
      exact ⟨cF.clm_apply cw,fun z hz=>⟨nearby_operator_keeps_vector _ _ (steps j bound z hz) (prev z hz).1 (prev z hz).2,
        idem _ (by simpa using inside (j+1) bound z (by simpa using hz)) _⟩⟩
  obtain ⟨cont,rim⟩:=walk N le_rfl
  exact ⟨W N,cont,fun z hz=>by simpa [hN.ne'] using rim z hz⟩

end
end Ericksen.Plane.Dilation
