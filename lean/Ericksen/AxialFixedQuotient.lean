import Ericksen.MarkedOrbitSpeeds
import Ericksen.DependentCylinderFamily

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility Meridian RadialLift

/-- For the analytically developed target radius, matching its squared speed
to the actual placed motion transfers the physical axial zero to the exact
local speed-Jacobian hypothesis of the dependent-speed classification. -/
theorem marked_speed_jacobian {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (spec : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (axial : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0)
    {T : ℝ} {R : P → ℝ} (target : (fun q : P => T*(R q)^2) =ᶠ[𝓝 y] speedSq t ∘ placedMeridianSlice f s y) :
    ∀ᶠ q in 𝓝 y,orbitSpeedJacobian (dot s.spin s.spin) T R q=0 := by
  have hz := axialIndependentAt_partial (axialIndependentAt_congr target
    (marked_target_speed_independent f s t y hy spec inj spin push axial))
  have hs : axialIndependentAt (fun q : P => dot s.spin s.spin*(q 0)^2) y := Eventually.of_forall fun _ => rfl
  filter_upwards [hz,axialIndependentAt_partial hs] with q dz ds
  simp [orbitSpeedJacobian,dz,ds]

/-- Given positive analytic quotient radius and the marked equality of
physical target speeds, the target radius is radial on the whole half-plane. -/
theorem marked_global_radial_radius {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (spec : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (axial : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0)
    {T : ℝ} (ht : T≠0) {R : P → ℝ} (rr : AnalyticOnNhd ℝ R {q | 0<q 0})
    (pr : ∀ q : P,0<q 0 → 0<R q)
    (target : (fun q : P => T*(R q)^2) =ᶠ[𝓝 y] speedSq t ∘ placedMeridianSlice f s y) :
    (∀ q : P,0<q 0 → partial₂ 1 R q=0) ∧ ∀ r j : ℝ,0<r → R ![r,j]=R ![r,0] :=
  radial_target_of_speed_patch (fun h => spin (dotProduct_self_eq_zero.mp h)) ht rr pr hy
    (marked_speed_jacobian f s t y hy spec inj spin push axial target)

/-- Global meridional shape and logarithmic phase under the signed area, axis, gradient and sourced pressure laws. -/
theorem marked_global_log_profile {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (spec : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (axial : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0)
    {R Z ψ : P → ℝ} {T κ B C k : ℝ}
    (pt : 0 < T) (hC : 0 ≤ C)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0})
    (rz : DifferentiableOn ℝ Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    (target : (fun q : P => T*(R q)^2) =ᶠ[𝓝 y] speedSq t ∘ placedMeridianSlice f s y)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0) :
    ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ κ*a^2*b = 1 ∧
      ∀ (r z : ℝ), 0 < r → R ![r,z] = a*r ∧ Z ![r,z] = b*z+Z ![r,0] ∧
        ψ ![r,z] = (k/(2*(T*a^2)))*Real.log r+ψ ![1,0] :=
  dependent_speed_log_profile (fun h => spin (dotProduct_self_eq_zero.mp h)) pt hC rr rz pos axis bound area hy
    (marked_speed_jacobian f s t y hy spec inj spin push axial target) reg grad source

/-- Agreement of the actual placement with the listed logarithmic cylinder,
under the full global quotient, trace, normalized placement and closed-force
hypotheses. The speed-dependence premise is derived at the actual axial-fixed mark. -/
theorem marked_listed_log_cylinder {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (spec : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (axial : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0)
    {R Z ψ : P → ℝ} {T κ rate B C k τ : ℝ}
    (pt : 0 < T) (hC : 0 ≤ C)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : ContDiffOn ℝ 2 Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    (target : (fun q : P => T*(R q)^2) =ᶠ[𝓝 y] speedSq t ∘ placedMeridianSlice f s y)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0)
    (trace : ∀ q : V, 0 < q 0 → (cylindricalGram (quotientPlacement R Z ψ κ rate) q).trace = τ)
    (mark : f.chart.base.coords = ![1,0,0])
    (agree : placed f.chart ∘ F3.source =ᶠ[𝓝 (![1,0,0] : V)] quotientPlacement R Z ψ κ rate)
    (closed : let force := divergence (fun y => (jac (placed f.chart) y).transpose*jac (placed f.chart) y)
      partialD 0 (fun y => force y 2) ![1,0,0] = partialD 2 (fun y => force y 0) ![1,0,0]) :
    ∃ (a b : ℝ) (ha : 0 < a) (v : a^2*κ*b = 1),
      listedFamily f.chart (.logCylinder a κ (rate*(k/(2*(T*a^2)))) b 1 ha one_pos v) :=
  listed_of_dependent_quotient (fun h => spin (dotProduct_self_eq_zero.mp h)) pt hC rr rz pos axis bound area hy
    (marked_speed_jacobian f s t y hy spec inj spin push axial target) reg grad source trace mark agree closed

end
end Ericksen.Plane.CylinderModes
