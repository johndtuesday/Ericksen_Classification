import Ericksen.LiftedLocalBound
import Ericksen.HarnackHolder
import Ericksen.WeightedLiouvilleReduction

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- For a single global representative, shifted Harnack and a scale-uniform
width of the essential range force equality at every two continuity points.
The center of the range is allowed to depend arbitrarily on the radius. -/
theorem equal_of_harnack_and_ranges {u : Space → ℝ} {h W : ℝ} (hh : 1 ≤ h)
    (har : shiftHarnack u h) (hW : 0 ≤ W) (a : ℝ → ℝ)
    (ranges : ∀ L : ℝ, 0 < L → ballRange u 0 (3*L/4) (a L-W) (a L+W))
    {p q : Space} (cp : ContinuousAt u p) (cq : ContinuousAt u q) : u p = u q := by
  obtain ⟨α,hα,holder⟩ := holder_of_ball_range hh
  let d := fiveLength (p-q)
  have ratio : Tendsto (fun L : ℝ => d/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have powlim : Tendsto (fun L : ℝ => (d/L)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const (0:ℝ) α (Or.inr hα.le)).tendsto.comp ratio
  have lim : Tendsto (fun L : ℝ => (16:ℝ)^α*(d/L)^α*(2*W)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (16:ℝ)^α)).mul powlim).mul_const (2*W)
  have mem (v : Space) : ∀ᶠ L : ℝ in atTop, v ∈ fiveBall (L/2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (2*fiveLength v)] with L hl hb
    exact (mem_fiveBall_iff_length (half_pos hl)).mpr (by linarith)
  have le : |u p-u q| ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℝ),mem p,mem q] with L hl hp hq
    have bound := holder har hl (show a L-W ≤ a L+W by linarith) (ranges L hl) p hp q hq cp cq
    simpa only [show a L+W-(a L-W) = 2*W by ring,d] using bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

/-- Remaining interior analytic obligation for the smooth quotient class.
A Harnack constant can depend on the admitted lift. It must work on every
translated ball and for all nonnegative shifts of that same phase. -/
def liftedShiftHarnack : Prop :=
  ∀ {A ψ H C}, RegularWeightedEquation A ψ H C → ∀ {lo : ℝ}, 0 < lo →
  (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
  (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
  ∃ h : ℝ, 1 ≤ h ∧ shiftHarnack (scalarLift ψ) h

/-- Local boundedness and the centered mean bound have been proved for the
actual phase. Shifted Harnack for that lift suffices for half-plane constancy. -/
theorem weighted_liouville_of_lifted_harnack {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (har : ∃ hh : ℝ, 1 ≤ hh ∧ shiftHarnack (scalarLift ψ) hh) :
    ∃ c : ℝ, EqOn ψ (fun _ => c) {y | 0 < y 0} := by
  obtain ⟨hh,hone,shift⟩ := har
  obtain ⟨M,hM,localBd⟩ := lifted_local_mean_bound lo H hlo h.coeff_nonneg
  let a := fun L : ℝ => ψ ![L,0]
  let W := M*Real.sqrt (radialFactor*C^2/volume.real (fiveBall 1))
  have nw : 0 ≤ W := mul_nonneg hM (Real.sqrt_nonneg _)
  apply phase_constant_of_equal_continuity_values h.phase_regular.continuousOn
  intro p q cp cq
  apply equal_of_harnack_and_ranges hone shift nw a _ cp cq
  intro L hL
  have bound := localBd h sym lower L (a L) hL
  have sd := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (centered_ball_average h.grad_nonneg h.phase_regular h.grad_bound hL)) hM
  apply bound.mono
  intro x hx mem
  have val := hx mem
  exact ⟨(sub_le_sub_left sd (a L)).trans val.1,val.2.trans (add_le_add_left sd (a L))⟩

end
end Ericksen.Plane.RadialLift
