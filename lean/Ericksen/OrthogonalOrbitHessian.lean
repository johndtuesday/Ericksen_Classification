import Ericksen.PairedOrbitExclusion

namespace Ericksen.OneTwist
open Ericksen.Phase Filter Topology
noncomputable section

/-- Coordinate Levi-Civita Hessian of the scalar b for E dt² + F dx².
The three equations say Hess b = λ g. All derivatives are Fréchet partials. -/
def orthogonalOrbitHessian (E F b : P → ℝ) (z : P) (lam : ℝ) : Prop :=
  let bt := partial₂ 0 b z; let bx := partial₂ 1 b z
  partial₂ 0 (partial₂ 0 b) z - partial₂ 0 E z/(2*E z)*bt
    + partial₂ 1 E z/(2*F z)*bx = lam*E z ∧
  partial₂ 1 (partial₂ 1 b) z + partial₂ 0 F z/(2*E z)*bt
    - partial₂ 1 F z/(2*F z)*bx = lam*F z ∧
  partial₂ 0 (partial₂ 1 b) z - partial₂ 1 E z/(2*E z)*bt
    - partial₂ 0 F z/(2*F z)*bx = 0

/-- The second partial of the physical length exp v includes the quadratic first jet. -/
theorem length_second_partial {v : P → ℝ} {z : P} (reg : ContDiffAt ℝ 2 v z) (i j : Fin 2) :
    partial₂ i (partial₂ j (fun y => Real.exp (v y))) z =
      Real.exp (v z)*(partial₂ i (partial₂ j v) z + partial₂ i v z*partial₂ j v z) := by
  have der (y : P) (d : DifferentiableAt ℝ v y) (k : Fin 2) :
      partial₂ k (fun x => Real.exp (v x)) y = partial₂ k v y * Real.exp (v y) := by
    unfold partial₂; rw [d.hasFDerivAt.exp.fderiv]; simp; ring
  have near := reg.eventually (by norm_num)
  rw [partial_germ (near.mono fun y h => der y (h.differentiableAt (by norm_num)) j) i]
  rw [partial_product (partial_differentiable reg j) (reg.differentiableAt (by norm_num)).exp,
    der z (reg.differentiableAt (by norm_num)) i]
  ring

/-- Substituting the two diagonal metric coefficients and the actual positive
length in the coordinate Hessian gives the log-ruler equations used in E.1.2. -/
theorem ruler_of_orthogonal_hessian {u v : P → ℝ} {z : P} {s h gain : ℝ}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (hs : s≠0) (hh : h≠0)
    (given : orthogonalOrbitHessian (fun y => s*Real.exp (2*u y))
      (fun y => h*Real.exp (-(2*u y+2*v y))) (fun y => Real.exp (v y)) z (Real.exp (v z)*gain)) :
    orbitRuler s h u v z gain := by
  have du := su.differentiableAt (by norm_num)
  have dv := sv.differentiableAt (by norm_num)
  have et (i : Fin 2) : partial₂ i (fun y => s*Real.exp (2*u y)) z =
      (2*partial₂ i u z)*(s*Real.exp (2*u z)) := by
    simpa using partial_exp_weight du dv i s 2 0
  have ex (i : Fin 2) : partial₂ i (fun y => h*Real.exp (-(2*u y+2*v y))) z =
      (-(2*partial₂ i u z+2*partial₂ i v z))*(h*Real.exp (-(2*u z+2*v z))) := by
    simpa only [neg_add, ←neg_mul] using partial_exp_weight du dv i h (-2) (-2)
  have db (i : Fin 2) : partial₂ i (fun y => Real.exp (v y)) z = partial₂ i v z*Real.exp (v z) := by
    simpa using partial_exp_weight du dv i 1 0 1
  obtain ⟨t,x,m⟩ := given
  simp only [et,ex,db,length_second_partial sv] at t x m
  dsimp only [orbitRuler]
  rw [show -2*u z = -(2*u z) by ring,Real.exp_neg]
  simp only [Real.exp_neg] at t x m
  constructor
  · convert congrArg (fun r : ℝ => r/(Real.exp (v z)*(s*Real.exp (2*u z)))) t using 1 <;>
      dsimp only <;> field_simp [hs,hh] <;> ring
  constructor
  · convert congrArg (fun r : ℝ => r/(Real.exp (v z)*(h*(Real.exp (2*u z+2*v z))⁻¹))) x using 1 <;>
      dsimp only <;> field_simp [hs,hh] <;> ring
  · apply sub_eq_zero.mp
    convert congrArg (fun r : ℝ => r/Real.exp (v z)) m using 1 <;>
      dsimp only <;> field_simp [hs,hh] <;> ring

/-- For the actual orbit length b = exp v and its two orthogonal quotient
metrics, the Euclidean screw Hessian laws on a neighborhood force G = 0.
The coefficients are those of NAB = 1 in the shared chart. -/
theorem orthogonal_screw_twist_zero {u v : P → ℝ} {z : P} {d₁ d₂ d₃ G : ℝ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃)
    (d₃₁ : d₃≠d₁) (volume : d₃*d₁*d₂=1)
    (laws : ∀ᶠ y in 𝓝 z,
      let b := fun w => Real.exp (v w)
      let E := fun w => Real.exp (2*u w)
      let F := fun w => Real.exp (-(2*u w+2*v w))
      orthogonalOrbitHessian E F b y (G^2/(4*b y^3)) ∧
      orthogonalOrbitHessian (fun w => d₃*E w) (fun w => d₁*F w) b y (d₂^2*G^2/(4*b y^3))) :
    G = 0 := by
  apply paired_orbit_twist_zero hu hv p₁ p₂ p₃ d₂₁ d₂₃ d₃₁ volume
  filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num), laws] with y su sv eq
  have weight : Real.exp (-4*v y) = (Real.exp (v y)^4)⁻¹ := by
    rw [show -4*v y = -(v y+v y+v y+v y) by ring, Real.exp_neg]
    simp only [Real.exp_add]; ring
  constructor
  · apply ruler_of_orthogonal_hessian su sv one_ne_zero one_ne_zero
    simp only [one_mul]
    rw [show Real.exp (v y)*(G^2/4*Real.exp (-4*v y)) = G^2/(4*Real.exp (v y)^3) by
      rw [weight]; field_simp; ring]
    exact eq.1
  · apply ruler_of_orthogonal_hessian su sv p₃.ne' p₁.ne'
    rw [show Real.exp (v y)*(d₂^2*(G^2/4*Real.exp (-4*v y))) = d₂^2*G^2/(4*Real.exp (v y)^3) by
      rw [weight]; field_simp; ring]
    exact eq.2

end
end Ericksen.OneTwist
