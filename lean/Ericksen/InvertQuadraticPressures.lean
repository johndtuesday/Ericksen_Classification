import Ericksen.ProfileStressDivergence

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Invert the two derivative-weighted pressure readings on the
invariant line. Only one of the two slopes has to be nonzero at the mark. -/
theorem invert_quadratic_pressure_profiles {u P Q : V → ℝ} {z : V} {s t A B : ℝ → ℝ}
    (cu : ContinuousAt u z) (ss : ContDiffAt ℝ ∞ s (u z)) (st : ContDiffAt ℝ ∞ t (u z))
    (sa : ContDiffAt ℝ ∞ A (u z)) (sb : ContDiffAt ℝ ∞ B (u z))
    (nz : deriv s (u z) ≠ 0 ∨ deriv t (u z) ≠ 0)
    (row : ∀ᶠ y in 𝓝 z, deriv s (u y)*P y - deriv t (u y)*Q y = A (u y) ∧
      deriv t (u y)*P y + deriv s (u y)*Q y = B (u y)) :
    ∃ p q : ℝ → ℝ, ContDiffAt ℝ ∞ p (u z) ∧ ContDiffAt ℝ ∞ q (u z) ∧
      ∀ᶠ y in 𝓝 z, P y = p (u y) ∧ Q y = q (u y) := by
  let d := fun v => (deriv s v)^2 + (deriv t v)^2
  have der {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f (u z)) : ContDiffAt ℝ ∞ (deriv f) (u z) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have sd : ContDiffAt ℝ ∞ d (u z) := ((der ss).pow 2).add ((der st).pow 2)
  have nd : d (u z) ≠ 0 := by
    dsimp [d]; rcases nz with live|live <;> nlinarith [sq_pos_of_ne_zero live, sq_nonneg (deriv s (u z)), sq_nonneg (deriv t (u z))]
  refine ⟨fun v => (deriv s v*A v + deriv t v*B v)/d v,
    fun v => (deriv s v*B v - deriv t v*A v)/d v,
    (((der ss).mul sa).add ((der st).mul sb)).div sd nd,
    (((der ss).mul sb).sub ((der st).mul sa)).div sd nd, ?_⟩
  filter_upwards [row, cu.tendsto.eventually (sd.continuousAt.eventually_ne nd)] with y h live
  constructor <;> apply (eq_div_iff live).mpr <;> rw [← h.1, ← h.2] <;> dsimp [d] <;> ring

/-- A smooth profile representing the regular coordinate itself has unit
slope there, even if the representing function was obtained by local choice. -/
theorem self_profile_unit_slope {u : V → ℝ} {s : ℝ → ℝ} {z : V}
    (su : ContDiffAt ℝ ∞ u z) (ss : ContDiffAt ℝ ∞ s (u z)) (reg : invariantGradient u z ≠ 0)
    (eq : ∀ᶠ y in 𝓝 z, u y = s (u y)) : deriv s (u z) = 1 := by
  have h := (gradient_of_profile_germ su ss eq).self_of_nhds
  obtain ⟨i, live⟩ : ∃ i, pd i u z ≠ 0 := by by_contra! h; exact reg (funext h)
  apply mul_right_cancel₀ live
  exact (congrFun h.symm i).trans (one_mul _).symm

end
end Ericksen.Variable
