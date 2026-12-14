import Ericksen.ProfileStressDivergence

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A regular scalar whose gradient generates a smooth potential's
gradient also parametrizes its coefficient. No regularity of the
proposed coefficient is assumed. -/
theorem normal_potential_coefficient {u f h : V → ℝ} {z : V}
    (su : ContDiffAt ℝ ∞ u z) (sf : ContDiffAt ℝ ∞ f z) (reg : invariantGradient u z ≠ 0)
    (law : ∀ᶠ y in 𝓝 z, invariantGradient f y = h y • invariantGradient u y) :
    ∃ k : ℝ → ℝ, ContDiffAt ℝ ∞ k (u z) ∧ ∀ᶠ y in 𝓝 z, h y = k (u y) := by
  obtain ⟨g, sg, eq⟩ := regular_scalar_factor su reg sf (by
    filter_upwards [law] with y hv v zero
    rw [invariant_directional_reading, hv]
    change dotProduct v (h y • invariantGradient u y) = 0
    rw [dotProduct_smul]; change h y * dot v (invariantGradient u y) = 0
    rw [← invariant_directional_reading, zero, mul_zero])
  obtain ⟨i, live⟩ : ∃ i, pd i u z ≠ 0 := by by_contra! h; exact reg (funext h)
  refine ⟨deriv g, (sg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ))), ?_⟩
  filter_upwards [law, gradient_of_profile_germ su sg eq, (pd_smooth su i).continuousAt.eventually_ne live] with y h₁ h₂ ne
  exact mul_right_cancel₀ ne (congrFun (h₁.symm.trans h₂) i)

/-- Subtract the weighted linear pressures from one quadratic pressure.
Differentiating the residual leaves only the derivatives of the weights
and the two normal eigenvalues. -/
theorem pressure_residual_gradient {T S : V → Mat} {u P Q R : V → ℝ} {a b : ℝ → ℝ} {x : V}
    (du : DifferentiableAt ℝ u x) (da : DifferentiableAt ℝ a (u x)) (db : DifferentiableAt ℝ b (u x))
    (dt : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (ds : ∀ i j, DifferentiableAt ℝ (fun y => S y i j) x) {L M : ℝ}
    (t : (T x).mulVec (invariantGradient u x) = L • invariantGradient u x)
    (s : (S x).mulVec (invariantGradient u x) = M • invariantGradient u x)
    (dp : DifferentiableAt ℝ P x) (dq : DifferentiableAt ℝ Q x) (dr : DifferentiableAt ℝ R x)
    (p : divergence T x = invariantGradient P x) (q : divergence S x = invariantGradient Q x)
    (r : divergence (fun y => a (u y) • T y + b (u y) • S y) x = invariantGradient R x) :
    invariantGradient (fun y => R y - a (u y)*P y - b (u y)*Q y) x =
      (deriv a (u x)*(L-P x) + deriv b (u x)*(M-Q x)) • invariantGradient u x := by
  have row := (principal_weight_divergence du da db dt ds t s).symm.trans r
  rw [p,q] at row
  have d := ((dr.hasFDerivAt.sub (((da.hasDerivAt.hasFDerivAt.comp x du.hasFDerivAt).mul dp.hasFDerivAt))).sub
    ((db.hasDerivAt.hasFDerivAt.comp x du.hasFDerivAt).mul dq.hasFDerivAt)).fderiv
  ext i
  change fderiv ℝ (fun y => R y - (a ∘ u) y * P y - (b ∘ u) y * Q y) x (basisVector i) = _
  rw [d]
  have e := congrFun row i
  simp [invariantGradient,pd] at e ⊢
  linear_combination -e

/-- One balanced stress with invariant-dependent weights gives a smooth
profile for the corresponding derivative-weighted sum of the two original
linear pressures. All three pressures may be chosen independently. -/
theorem weighted_linear_pressure_profile {T S : V → Mat} {u P Q R : V → ℝ} {a b L M : ℝ → ℝ} {z : V}
    (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z ≠ 0)
    (sa : ContDiffAt ℝ ∞ a (u z)) (sb : ContDiffAt ℝ ∞ b (u z))
    (sl : ContDiffAt ℝ ∞ L (u z)) (sm : ContDiffAt ℝ ∞ M (u z))
    (st : ∀ᶠ x in 𝓝 z, ∀ i j, ContDiffAt ℝ ∞ (fun y => T y i j) x)
    (ss : ∀ᶠ x in 𝓝 z, ∀ i j, ContDiffAt ℝ ∞ (fun y => S y i j) x)
    (eig : ∀ᶠ x in 𝓝 z, (T x).mulVec (invariantGradient u x) = L (u x) • invariantGradient u x ∧
      (S x).mulVec (invariantGradient u x) = M (u x) • invariantGradient u x)
    (bp : pressureBalances T P z) (bq : pressureBalances S Q z)
    (sr : ContDiffAt ℝ ∞ R z)
    (br : pressureBalances (fun y => a (u y) • T y + b (u y) • S y) R z) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h (u z) ∧
      ∀ᶠ y in 𝓝 z, deriv a (u y)*P y + deriv b (u y)*Q y = h (u y) := by
  let F := fun y => R y - a (u y)*P y - b (u y)*Q y
  have sp := smooth_pressure_of_stress st bp
  have sq := smooth_pressure_of_stress ss bq
  have au := sa.comp z su
  have bu := sb.comp z su
  have d {f : V → ℝ} (sf : ContDiffAt ℝ ∞ f z) : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    ((sf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono fun _ hx => hx.differentiableAt (by decide)
  have d' {f : ℝ → ℝ} (sf : ContDiffAt ℝ ∞ f (u z)) : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f (u x) :=
    su.continuousAt.tendsto.eventually (((sf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono fun _ hx => hx.differentiableAt (by decide))
  have sf : ContDiffAt ℝ ∞ F z := (sr.sub (au.mul sp)).sub (bu.mul sq)
  obtain ⟨k, sk, eq⟩ := normal_potential_coefficient su sf reg (h := fun x =>
    deriv a (u x)*(L (u x)-P x) + deriv b (u x)*(M (u x)-Q x)) (by
      filter_upwards [d su, d' sa, d' sb, st, ss, eig, bp, bq, br] with x du da db ht hs es p q r
      exact pressure_residual_gradient du da db (fun i j => (ht i j).differentiableAt (by simp))
        (fun i j => (hs i j).differentiableAt (by simp)) es.1 es.2 p.1 q.1 r.1 (funext p.2) (funext q.2) (funext r.2))
  have der {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f (u z)) : ContDiffAt ℝ ∞ (deriv f) (u z) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  refine ⟨fun t => deriv a t * L t + deriv b t * M t - k t,
    (((der sa).mul sl).add ((der sb).mul sm)).sub sk, ?_⟩
  filter_upwards [eq] with y e; linarith

end
end Ericksen.Variable
