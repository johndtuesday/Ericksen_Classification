import Ericksen.OrbitRulerProducts
import Ericksen.OrbitShearSigns

namespace Ericksen.OneTwist
open Ericksen.Phase Filter Topology
noncomputable section

/-- A C² pair on an actual neighborhood cannot satisfy both measured
log-product laws and the mixed quotient Hessian with k − ℓ = 1 and nonzero
shear. Mixed-partial commutation follows from regularity at the base point. -/
theorem log_products_impossible {u v : P → ℝ} {z : P} {k ℓ C : ℝ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (gap : k-ℓ=1) (hk : k≠0) (hl : ℓ≠0) (pos : 0<C)
    (first : (fun y => partial₂ 1 u y * partial₂ 1 v y) =ᶠ[𝓝 z]
      fun y => (k*C)*Real.exp (-2*u y-6*v y))
    (second : (fun y => (partial₂ 0 u y+partial₂ 0 v y)*partial₂ 0 v y) =ᶠ[𝓝 z]
      fun y => (ℓ*C)*Real.exp (2*u y-4*v y))
    (mixed : partial₂ 0 (partial₂ 1 v) z =
      partial₂ 1 u z * partial₂ 0 v z - (partial₂ 0 u z+2*partial₂ 0 v z)*partial₂ 1 v z) :
    False := by
  have du := hu.differentiableAt (by norm_num)
  have dv := hv.differentiableAt (by norm_num)
  have e₁ := first.self_of_nhds
  have e₂ := second.self_of_nhds
  dsimp only at e₁ e₂
  have dt := partial_germ first 0
  have dx := partial_germ second 1
  simp only [sub_eq_add_neg, ←neg_mul] at dt dx
  rw [partial_product (partial_differentiable hu 1) (partial_differentiable hv 1),
    partial_exp_weight du dv] at dt
  rw [partial_product ((partial_differentiable hu 0).add (partial_differentiable hv 0))
    (partial_differentiable hv 0),partial_exp_weight du dv] at dx
  have add : partial₂ 1 (fun y => partial₂ 0 u y + partial₂ 0 v y) z =
      partial₂ 1 (partial₂ 0 u) z + partial₂ 1 (partial₂ 0 v) z := by
    exact DFunLike.congr_fun (((partial_differentiable hu 0).hasFDerivAt.add
      (partial_differentiable hv 0).hasFDerivAt).fderiv) _
  rw [add,mixed_partials hu 1 0,mixed_partials hv 1 0] at dx
  apply orbit_sign_exclusion (uxt:=partial₂ 0 (partial₂ 1 u) z) gap hk hl (mul_pos pos (Real.exp_pos _)) (mul_pos pos (Real.exp_pos _))
    (e₁.trans (mul_assoc ..)) (e₂.trans (mul_assoc ..)) mixed
  · rw [e₁]; simpa only [sub_eq_add_neg, ←neg_mul] using dt
  · rw [e₂]; simpa only [sub_eq_add_neg, ←neg_mul] using dx

/-- Appendix E.1.2 on an open quotient chart. For any ordering of the distinct
positive unit-product stretches, the two actual log-coordinate Hessian systems
force the constant twist invariant G to vanish. No nonzero partial is assumed. -/
theorem paired_orbit_twist_zero {u v : P → ℝ} {z : P} {d₁ d₂ d₃ G : ℝ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (p₁ : 0<d₁) (_p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃)
    (d₃₁ : d₃≠d₁) (volume : d₃*d₁*d₂=1)
    (rulers : ∀ᶠ y in 𝓝 z,
      orbitRuler 1 1 u v y (G^2/4*Real.exp (-4*v y)) ∧
      orbitRuler d₃ d₁ u v y (d₂^2*(G^2/4*Real.exp (-4*v y)))) : G=0 := by
  by_contra nz
  have den := sub_ne_zero.mpr d₃₁
  have pr := rulers.mono fun y h => orbit_ruler_products p₁.ne' p₃.ne' den volume h.1 h.2
  apply log_products_impossible hu hv (k:=(d₂-d₁)/(d₃-d₁)) (ℓ:=(d₂-d₃)/(d₃-d₁))
    (C:=G^2/4) (by field_simp [den])
    (div_ne_zero (sub_ne_zero.mpr d₂₁) den) (div_ne_zero (sub_ne_zero.mpr d₂₃) den)
    (by positivity) (pr.mono fun _ h => h.1) (pr.mono fun _ h => h.2)
  exact rulers.self_of_nhds.1.2.2

end
end Ericksen.OneTwist
