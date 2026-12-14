import Ericksen.OrthogonalOrbitHessian
import Ericksen.EuclideanOrbitLength

namespace Ericksen.OneTwist
open Ericksen.Phase Filter Topology
noncomputable section

/-- Coefficient of α ∧ dα in the oriented adapted chart for
α = H (dy + Q dt). Here H is an arbitrary squared orbit length.
Scaling α by d₂ multiplies this coefficient by d₂² in the same volume. -/
theorem orbit_twist_coefficient {H Q : P → ℝ} {p : P} (h : DifferentiableAt ℝ H p)
    (q : DifferentiableAt ℝ Q p) (d : ℝ) :
    (d*H p*Q p)*partial₂ 1 (fun y => d*H y) p -
      (d*H p)*partial₂ 1 (fun y => (d*H y)*Q y) p = -(d^2*H p^2*partial₂ 1 Q p) := by
  rw [partial_product (h.const_mul d) q]
  ring

/-- Pulling the two local Euclidean length laws back to the same scalar b
requires rescaling both its field and its Hessian. Constant rescaling of a
scalar is valid at the level of the coordinate Levi-Civita Hessian. -/
theorem hessian_remove_length_scale {E F b : P → ℝ} {z : P} {c lam : ℝ}
    (hc : c≠0) (h : ContDiffAt ℝ 2 b z)
    (eq : orthogonalOrbitHessian E F (fun y => c*b y) z (c*lam)) :
    orthogonalOrbitHessian E F b z lam := by
  have scale {f : P → ℝ} {p : P} (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
      partial₂ i (fun y => c*f y) p = c*partial₂ i f p := by
    unfold partial₂; rw [(hf.hasFDerivAt.const_mul c).fderiv]; simp
  have first := scale (h.differentiableAt (by norm_num))
  have second (i j : Fin 2) :
      partial₂ i (partial₂ j (fun y => c*b y)) z = c*partial₂ i (partial₂ j b) z := by
    rw [partial_germ ((h.eventually (by norm_num)).mono fun p hp => scale (hp.differentiableAt (by norm_num)) j) i,
      scale (partial_differentiable h j)]
  obtain ⟨t,x,m⟩ := eq
  simp only [first,second] at t x m
  constructor
  · apply mul_left_cancel₀ hc; linear_combination t
  constructor
  · apply mul_left_cancel₀ hc; linear_combination x
  · apply mul_left_cancel₀ hc; linear_combination m

/-- The physical length in the second ruler is √d₂ b and its signed twist
is d₂²G. Giving the screw Hessian law in each ruler for its *own* length
then forces G to vanish, with an arbitrary constant-simple unit-product spectrum. -/
theorem matched_screw_lengths_exclude_shear {u v : P → ℝ} {z : P} {d₁ d₂ d₃ G : ℝ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃)
    (d₃₁ : d₃≠d₁) (volume : d₃*d₁*d₂=1)
    (laws : ∀ᶠ y in 𝓝 z,
      let b := fun w => Real.exp (v w)
      let E := fun w => Real.exp (2*u w)
      let F := fun w => Real.exp (-(2*u w+2*v w))
      orthogonalOrbitHessian E F b y (G^2/(4*b y^3)) ∧
      orthogonalOrbitHessian (fun w => d₃*E w) (fun w => d₁*F w)
        (fun w => Real.sqrt d₂*b w) y ((d₂^2*G)^2/(4*(Real.sqrt d₂*b y)^3))) : G=0 := by
  apply orthogonal_screw_twist_zero hu hv p₁ p₂ p₃ d₂₁ d₂₃ d₃₁ volume
  filter_upwards [laws,hv.eventually (by norm_num)] with y eq reg
  refine ⟨eq.1, hessian_remove_length_scale (c:=Real.sqrt d₂) (Real.sqrt_pos.2 p₂).ne' reg.exp ?_⟩
  have sq := Real.sq_sqrt p₂.le
  have scale (b : ℝ) (hb : b≠0) :
      Real.sqrt d₂*(d₂^2*G^2/(4*b^3)) = (d₂^2*G)^2/(4*(Real.sqrt d₂*b)^3) := by
    field_simp [hb,(Real.sqrt_pos.2 p₂).ne']
    linear_combination (4*d₂^2*G^2*b^3*((Real.sqrt d₂)^2+d₂))*sq
  rw [scale _ (Real.exp_ne_zero _)]
  exact eq.2

end
end Ericksen.OneTwist
