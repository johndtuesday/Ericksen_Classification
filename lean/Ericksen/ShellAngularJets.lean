import Ericksen.SpinningShellFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- First and second derivatives of the actual meridional shell profile,
including the radial acceleration of its circle. -/
theorem shell_meridian_derivatives (Q : V → ℝ) (p : V) (L : V →L[ℝ] V) (θ φ : ℝ)
    (reg : ContDiffAt ℝ 2 Q (p+L (polarDirections θ φ 0))) :
    let E:=polarDirections θ φ;let R:=L (E 0);let M:=L (E 1);let x:=p+R
    let f:=fun s=>Q (p+L (polarDirections s φ 0))
    deriv f θ=fderiv ℝ Q x M ∧ deriv (deriv f) θ=scalarHessian Q x M M-fderiv ℝ Q x R := by
  dsimp only
  have path (s : ℝ):= (L.hasFDerivAt.comp_hasDerivAt s (polar_meridian_jets s φ).1).const_add p
  have acc:=L.hasFDerivAt.comp_hasDerivAt θ (polar_meridian_jets θ φ).2
  refine ⟨((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt θ (path θ)).deriv,?_⟩
  simpa only [map_neg,sub_eq_add_neg] using scalar_curve_second Q _ _ θ _ reg (Eventually.of_forall path) acc

/-- Actual azimuthal derivatives in a rotated, scaled physical shell.
No spherical coordinate identity for the Laplacian is postulated. -/
theorem shell_azimuth_derivatives (Q : V → ℝ) (p : V) (L : V →L[ℝ] V) (θ φ : ℝ)
    (reg : ContDiffAt ℝ 2 Q (p+L (polarDirections θ φ 0))) :
    let E:=polarDirections θ φ;let S:=Real.sin θ;let C:=Real.cos θ
    let x:=p+L (E 0);let V₁:=L (S • E 2);let W:=L (-(S^2) • E 0-(S*C) • E 1)
    let f:=fun t=>Q (p+L (polarDirections θ t 0))
    deriv f φ=fderiv ℝ Q x V₁ ∧ deriv (deriv f) φ=scalarHessian Q x V₁ V₁+fderiv ℝ Q x W := by
  dsimp only
  have path (s : ℝ):=(L.hasFDerivAt.comp_hasDerivAt s (polar_azimuth_jets θ s).1).const_add p
  exact ⟨((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt φ (path φ)).deriv,
    scalar_curve_second Q _ _ φ _ reg (Eventually.of_forall path) (L.hasFDerivAt.comp_hasDerivAt φ (polar_azimuth_jets θ φ).2)⟩

/-- The differentiated Euler law eliminates the radial Hessian reading,
leaving the actual azimuthal velocity and acceleration. -/
theorem spinning_radial_hessian (Q : V → ℝ) (Y : Generator 1) (x R A W : V) (ω : ℝ)
    (reg : ContDiffAt ℝ 2 Q x) (law : ∀ᶠ y in 𝓝 x,fderiv ℝ Q y (Y.field y)=2*Q y)
    (vel : Y.field x=R+ω • A) (rotR : Y.rotation R=ω • A) (rotA : Y.rotation A=ω • W) :
    scalarHessian Q x R R=2*Q x-3*ω*fderiv ℝ Q x A+
      ω^2*(scalarHessian Q x A A+fderiv ℝ Q x W) := by
  have a:=degree_two_hessian_row Q Y x R reg law
  have b:=degree_two_hessian_row Q Y x A reg law
  have c:=law.self_of_nhds
  have sym : scalarHessian Q x R A=scalarHessian Q x A R:=reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) R A
  simp only [vel,rotR,rotA,map_add,map_smul,smul_eq_mul,sym] at a b c
  linear_combination a-ω*b+c

/-- The orbit homogeneity of an actual differentiable scalar gives the
Euler equation by differentiating at time zero. -/
theorem proper_orbit_euler (Q : V → ℝ) (Y : Generator 1) (p x : V) (cen : Y.field p=0)
    (reg : DifferentiableAt ℝ Q x)
    (orb : ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y p x t)=Real.exp (2*t)*Q x) :
    fderiv ℝ Q x (Y.field x)=2*Q x := by
  obtain ⟨start,vel⟩:=proper_ray_time Y p x cen 0
  have left : HasFDerivAt Q (fderiv ℝ Q x) (properRay Y p x 0):=by rw [start];exact reg.hasFDerivAt
  have d:=left.comp_hasDerivAt 0 vel
  have e:=(((Real.hasDerivAt_exp _).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ))).mul_const (Q x))
  have a:=d.unique (e.congr_of_eventuallyEq orb)
  simpa [start] using a
end
end Ericksen.Plane.Dilation
