import Ericksen.DependentCylinderFamily

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase RadialLift
open scoped ContDiff
noncomputable section

/-- At any two off-axis base points, local dependence of the two speed
squares is equivalent to local vanishing of the axial phase differential.
The forward source is nonzero, the physical forward mobility is uniformly
positive and bounded, and the fields are real analytic on the quotient. -/
theorem speed_patch_iff_phase_patch {R ψ : P → ℝ} {G T lo H C k : ℝ}
    (g : G ≠ 0) (t : 0 < T) (positive : ∀ y : P, 0 < y 0 → 0 < R y)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rp : AnalyticOnNhd ℝ ψ {y | 0 < y 0})
    (hlo : 0 < lo) (hc : 0 ≤ C) (hk : k ≠ 0)
    (range : ∀ y : P, 0 < y 0 → lo ≤ T*(R y)^2/(y 0)^2 ∧ T*(R y)^2/(y 0)^2 ≤ H)
    (grad : halfPlaneGradientBound ψ C) (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun y => T*(R y)^2/(y 0)^2)) ψ y = k*y 0)
    {x v : P} (hx : 0 < x 0) (hv : 0 < v 0) :
    (∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0) ↔ (∀ᶠ y in 𝓝 v, partial₂ 1 ψ y = 0) := by
  let a := fun y : P => T*(R y)^2/(y 0)^2
  have smooth : ContDiffOn ℝ 1 a {y | 0 < y 0} := by
    intro y hy
    have num := contDiffAt_const (c := T) |>.mul (((rr y hy).contDiffAt (n := 1)).pow 2)
    exact (num.div (((ContinuousLinearMap.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt).pow 2) (pow_ne_zero 2 (ne_of_gt hy))).contDiffWithinAt
  have equiv := radial_mobility_iff_zero_axial_phase hlo hc hk smooth range
    (show ContDiffOn ℝ 2 ψ {y | 0 < y 0} from fun y hy => (rp y hy).contDiffAt.contDiffWithinAt) grad source
  have nh (p : P) (hp : 0 < p 0) : ∀ᶠ y : P in 𝓝 p, 0 < y 0 :=
    (continuous_apply (0 : Fin 2)).continuousAt.eventually (lt_mem_nhds hp)
  constructor
  · intro patch
    have rad := (radial_target_of_speed_patch g t.ne' rr positive hx patch).2
    have zero := equiv.mp (fun r hr z => by simp only [a,rad r z hr,Matrix.cons_val_zero])
    exact (nh v hv).mono zero
  · intro patch
    have ax := continue_axial_partial rp hv patch
    have ar := equiv.mpr ax
    have fixed (r : ℝ) (hr : 0 < r) (z : ℝ) : R ![r,z] = R ![r,0] := by
      have eq := ar r hr z
      change T*(R ![r,z])^2/r^2 = T*(R ![r,0])^2/r^2 at eq
      have sq := mul_left_cancel₀ t.ne' ((div_left_inj' (pow_ne_zero 2 hr.ne')).mp eq)
      exact (sq_eq_sq₀ (positive ![r,z] hr).le (positive ![r,0] hr).le).mp sq
    filter_upwards [nh x hx] with y hy
    have rep : y = ![y 0,y 1] := by ext i; fin_cases i <;> rfl
    have d := (rr y hy).differentiableAt
    have line := axial_line_derivative (rep ▸ d)
    have const : (fun z : ℝ => R ![y 0,z]) = (fun _ => R ![y 0,0]) := funext (fixed _ hy)
    have zero : partial₂ 1 R y = 0 := by
      unfold partial₂
      conv_lhs => arg 1; rw [rep]
      exact line.unique (by rw [const]; exact hasDerivAt_const _ _)
    rw [orbit_speed_jacobian_eq d,zero,mul_zero]

end
end Ericksen.Plane.Meridian
