import Ericksen.RadialMeridian
import Ericksen.PhaseSystem
import Mathlib.Analysis.Analytic.Uniqueness

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase RadialLift
noncomputable section

/-- Coefficient of dr ∧ dz in the exterior product of the two actual
speed differentials, with squared speeds G r² and T R². -/
def orbitSpeedJacobian (G T : ℝ) (R : P → ℝ) (y : P) : ℝ :=
  let U := fun p : P => G*(p 0)^2
  let V := fun p : P => T*(R p)^2
  partial₂ 0 U y * partial₂ 1 V y - partial₂ 1 U y * partial₂ 0 V y

/-- Vanishing of an axial partial on one neighborhood propagates throughout
the connected positive half-plane if the function is real analytic there. -/
theorem continue_axial_partial {f : P → ℝ} (reg : AnalyticOnNhd ℝ f {y | 0 < y 0})
    {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, partial₂ 1 f y = 0) :
    ∀ y : P, 0 < y 0 → partial₂ 1 f y = 0 := by
  have analytic : AnalyticOnNhd ℝ (partial₂ 1 f) {y | 0 < y 0} := fun y hy =>
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector 1 : P)).analyticAt _).comp (reg y hy).fderiv
  have conv : Convex ℝ {y : P | 0 < y 0} :=
    convex_halfSpace_gt (f := fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  exact fun y hy => analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero conv.isPreconnected hx patch hy

private theorem speed_partial {f : P → ℝ} {y : P} (d : DifferentiableAt ℝ f y)
    (v : ℝ) (i : Fin 2) :
    partial₂ i (fun p => v*(f p)^2) y = 2*v*f y*partial₂ i f y := by
  unfold partial₂
  simp only [pow_two]
  rw [((d.hasFDerivAt.mul d.hasFDerivAt).const_mul v).fderiv]
  simp
  ring

theorem orbit_speed_jacobian_eq {R : P → ℝ} {y : P} (d : DifferentiableAt ℝ R y) (G T : ℝ) :
    orbitSpeedJacobian G T R y = 4*G*T*y 0*R y*partial₂ 1 R y := by
  unfold orbitSpeedJacobian
  simp only [speed_partial d,speed_partial (differentiableAt_apply 0 y)]
  simp [partial₂,(hasFDerivAt_apply (𝕜 := ℝ) 0 y).fderiv,basisVector]
  ring

/-- Local dependence of squared orbit speeds forces R_z=0 globally and
R(r,z)=R(r,0) on the entire developed quotient. -/
theorem radial_target_of_speed_patch {R : P → ℝ} {G T : ℝ} (g : G ≠ 0) (t : T ≠ 0)
    (reg : AnalyticOnNhd ℝ R {y | 0 < y 0}) (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0) :
    (∀ y : P, 0 < y 0 → partial₂ 1 R y = 0) ∧
      ∀ (r z : ℝ), 0 < r → R ![r,z] = R ![r,0] := by
  have axial : ∀ y : P, 0 < y 0 → partial₂ 1 R y = 0 := by
    apply continue_axial_partial reg hx
    have nh : {y : P | 0 < y 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hx
    filter_upwards [patch,nh] with y wedge hy
    rw [orbit_speed_jacobian_eq (reg y hy).differentiableAt] at wedge
    exact (mul_eq_zero.mp wedge).resolve_left (by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) g) t) (ne_of_gt hy)) (pos y hy).ne')
  exact ⟨axial,fun r z hr => (radial_phase_of_zero_axial_derivative
    (fun y hy => (reg y hy).differentiableAt.differentiableWithinAt) axial hr z).1⟩

/-- Meridional scaling for a genuinely two-variable quotient map, starting
with dU ∧ dV=0 on a neighborhood and the two-variable volume determinant. -/
theorem meridional_map_of_speed_patch {R Z : P → ℝ} {G T κ B : ℝ} (g : G ≠ 0) (t : T ≠ 0)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0})
    (rz : DifferentiableOn ℝ Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0) :
    ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ κ*a^2*b = 1 ∧
      ∀ (r z : ℝ), 0 < r → R ![r,z] = a*r ∧ Z ![r,z] = b*z+Z ![r,0] := by
  obtain ⟨zero,flat⟩ := radial_target_of_speed_patch g t rr pos hx patch
  let profile := fun r : ℝ => R ![r,0]
  have differential (r z : ℝ) (hr : 0 < r) : HasDerivAt profile (partial₂ 0 R ![r,z]) r :=
    (radial_line_derivative ((rr ![r,z] hr).differentiableAt)).congr_of_eventuallyEq
      ((lt_mem_nhds hr).mono fun u hu => (flat u z hu).symm)
  have radialArea (r z : ℝ) (hr : 0 < r) :
      κ*profile r*deriv profile r*fderiv ℝ Z ![r,z] (basisVector 1) = r := by
    have atPoint := area ![r,z] hr
    rw [zero _ hr,flat r z hr,zero_mul,sub_zero] at atPoint
    rw [(differential r z hr).deriv]
    simpa only [profile,partial₂,mul_assoc] using atPoint
  obtain ⟨a,b,ha,hb,vol,shape⟩ := radial_meridional_map
    (fun r hr => (differential r 0 hr).differentiableAt.differentiableWithinAt)
    rz (fun r hr => pos ![r,0] hr) axis (fun r z hr => bound ![r,z] hr) radialArea
  exact ⟨a,b,ha,hb,vol,fun r z hr => ⟨(flat r z hr).trans (shape r hr).1,(shape r hr).2 z⟩⟩

end
end Ericksen.Plane.Meridian
