import Ericksen.ShellAngularJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Angular differential operator on a degree-two scalar on a corotating
shell. Positive azimuth follows the spin cross product about the third axis. -/
def shellOperator (ω : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  deriv (deriv (fun s=>f s φ)) θ+Real.cos θ/Real.sin θ*deriv (fun s=>f s φ) θ+
    ((Real.sin θ^2)⁻¹+ω^2)*deriv (deriv (f θ)) φ-5*ω*deriv (f θ) φ+6*f θ φ

/-- Constant multiplication commutes with the full differential operator. -/
theorem shell_operator_scale (ω c : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    shellOperator ω (fun s t=>c*f s t) θ φ=c*shellOperator ω f θ φ := by
  simp only [shellOperator,deriv_const_mul_field',deriv_const_mul_field];ring

/-- In a proper spin-aligned frame, the pulled-back Cartesian spin is
the signed axial cross product, including the physical radius factor. -/
theorem shell_rotation_read (Y : Generator 1) (U : Mat) (r ω : ℝ)
    (ort : U.transpose*U=1) (pos : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (v : V) :
    Y.rotation ((r • Cartesian.linear U) v)=ω • (r • Cartesian.linear U) (crossProduct (basisVector 2) v) := by
  simp only [Y.rotation_eq_cross,spin,ContinuousLinearMap.smul_apply,Cartesian.linear_apply,map_smul,
    LinearMap.smul_apply,proper_cross_image U ort pos]
  module

/-- The trace in three rotated spherical directions of length r is r^2
times the physical Laplacian. -/
theorem shell_trace (Q : V → ℝ) (x : V) (U : Mat) (r θ φ : ℝ) (ort : U.transpose*U=1)
    (reg : ContDiffAt ℝ 2 Q x) :
    let E:=fun i=>(r • Cartesian.linear U) (polarDirections θ φ i);let H:=scalarHessian Q x
    H (E 0) (E 0)+H (E 1) (E 1)+H (E 2) (E 2)=r^2*shearLaplacian Q x := by
  dsimp only
  rw [laplacian_hessian Q x reg,←bilinear_trace_ruler _ _ (polar_directions_orthogonal U ort θ φ)]
  simp only [Fin.sum_univ_three,ContinuousLinearMap.smul_apply,Cartesian.linear_apply,map_smul,smul_eq_mul]
  ring

/-- At every regular shell coordinate, the local physical degree-two
Euler law determines the angular operator of the normalized radius
profile exactly as the Cartesian Laplacian at that point. -/
theorem local_shell_laplacian (Q : V → ℝ) (Y : Generator 1) (p : V) (U : Mat) (r θ φ ω : ℝ)
    (cen : Y.field p=0) (ort : U.transpose*U=1) (pos : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (nr : r≠0) (ns : Real.sin θ≠0)
    (reg : ContDiffAt ℝ 2 Q (shellPoint p U r θ φ))
    (law : ∀ᶠ y in 𝓝 (shellPoint p U r θ φ),fderiv ℝ Q y (Y.field y)=2*Q y) :
    shellOperator ω (shellProfile Q p U r) θ φ=shearLaplacian Q (shellPoint p U r θ φ) := by
  let L:=r • Cartesian.linear U
  let E:=polarDirections θ φ
  let R:=L (E 0);let M:=L (E 1);let A:=L (E 2)
  let S:=Real.sin θ;let C:=Real.cos θ
  let V₁:=L (S • E 2);let W:=L (-(S^2) • E 0-(S*C) • E 1)
  let x:=p+R
  let g:=fderiv ℝ Q x;let H:=scalarHessian Q x
  have pt (s t : ℝ) : shellPoint p U r s t=p+L (polarDirections s t 0):=by simp [shellPoint,L,Cartesian.linear_apply]
  rw [pt] at reg law ⊢
  have velR : Y.rotation R=ω • V₁:=by rw [show R=L (E 0) from rfl,shell_rotation_read Y U r ω ort pos spin,(polar_spin_actions θ φ).1]
  have velV : Y.rotation V₁=ω • W:=by rw [show V₁=L (S • E 2) from rfl,shell_rotation_read Y U r ω ort pos spin,(polar_spin_actions θ φ).2]
  have vel : Y.field x=R+ω • V₁:=by rw [proper_centered_velocity Y p x cen,show x-p=R by simp [x],velR]
  have radial:=spinning_radial_hessian Q Y x R V₁ W ω reg law vel velR velV
  have euler:=law.self_of_nhds
  change g (Y.field x)=2*Q x at euler
  rw [vel,map_add,map_smul,smul_eq_mul] at euler
  obtain ⟨t1,t2⟩:=shell_meridian_derivatives Q p L θ φ reg
  obtain ⟨a1,a2⟩:=shell_azimuth_derivatives Q p L θ φ reg
  let f:=fun s t=>Q (p+L (polarDirections s t 0))
  change deriv (fun s=>f s φ) θ=g M at t1
  change deriv (deriv (fun s=>f s φ)) θ=H M M-g R at t2
  change deriv (f θ) φ=g V₁ at a1
  change deriv (deriv (f θ)) φ=H V₁ V₁+g W at a2
  have hv : H V₁ V₁=S^2*H A A:=by simp [V₁,A,map_smul,smul_eq_mul,pow_two,mul_assoc]
  have gw : g W= -(S^2)*g R-S*C*g M:=by simp [W,R,M,smul_eq_mul]
  have tr:=shell_trace Q x U r θ φ ort reg
  change H R R+H M M+H A A=r^2*shearLaplacian Q x at tr
  change H R R=2*Q x-3*ω*g V₁+ω^2*(H V₁ V₁+g W) at radial
  have raw : shellOperator ω f θ φ=r^2*shearLaplacian Q x := by
    unfold shellOperator
    rw [t1,t2,a1,a2,←tr,radial]
    change _+6*Q x=_
    change H M M-g R+C/S*g M+((S^2)⁻¹+ω^2)*(H V₁ V₁+g W)-5*ω*g V₁+6*Q x=_
    rw [hv,gw]
    have ne : S≠0:=ns
    rw [show g R=2*Q x-ω*g V₁ by linarith only [euler]]
    field_simp [ne];ring
  have prof : shellProfile Q p U r=fun s t=>(r^2)⁻¹*f s t:=by funext s t;simp only [shellProfile,pt,f]
  rw [prof,shell_operator_scale,raw];field_simp [nr];rfl
end
end Ericksen.Plane.Dilation
