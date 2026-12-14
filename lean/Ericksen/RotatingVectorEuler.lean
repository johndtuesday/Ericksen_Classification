import Ericksen.PolarMeridianFlatness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Centered displacement measured by an arbitrary Cartesian linear covector. -/
def displacementReading (l : V →L[ℝ] ℝ) (F : V→V) (p x : V) : ℝ := l (F x-p)

/-- The local matching law for the two similarities induces a coupled Euler
equation for every Cartesian component and for every linear combination of components. -/
theorem measured_similarity_euler (l : V →L[ℝ] ℝ) (F : V→V) (D Y : Generator 1) (p x : V)
    (ctr : D.field p=0) (reg : DifferentiableAt ℝ F x)
    (law : fderiv ℝ F x (Y.field x)=D.field (F x)) :
    fderiv ℝ (displacementReading l F p) x (Y.field x)=displacementReading l F p x+
      displacementReading (l.comp D.rotation) F p x := by
  have d:=l.hasFDerivAt.comp x (reg.hasFDerivAt.sub_const p)
  rw [show fderiv ℝ (displacementReading l F p) x=(l.comp (fderiv ℝ F x)) from d.fderiv]
  simp only [ContinuousLinearMap.comp_apply,law,proper_centered_velocity D p _ ctr,map_add,displacementReading]

/-- Differentiating the coupled Euler law retains the target rotation as a
source term and subtracts the source spin acting on the test direction. -/
theorem coupled_euler_hessian (Q B : V→ℝ) (Y : Generator 1) (x v : V)
    (reg : ContDiffAt ℝ 2 Q x) (db : DifferentiableAt ℝ B x)
    (law : ∀ᶠ y in 𝓝 x,fderiv ℝ Q y (Y.field y)=Q y+B y) :
    scalarHessian Q x v (Y.field x)=fderiv ℝ B x v-fderiv ℝ Q x (Y.rotation v) := by
  have grad:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have left:=grad.hasFDerivAt.clm_apply (similarity_field_derivative Y x)
  have right:=((reg.differentiableAt (by decide)).hasFDerivAt.add db.hasFDerivAt)
  have e:=DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq law)) v
  simp [ContinuousLinearMap.comp_apply,scalarHessian] at e ⊢;linarith

/-- At unit radius the material radial Hessian is determined by the first two
target-spin readings and the first two azimuthal jets of the development. -/
theorem coupled_radial_hessian (Q B E : V→ℝ) (Y : Generator 1) (x R P W : V) (ω : ℝ)
    (reg : ContDiffAt ℝ 2 Q x) (db : DifferentiableAt ℝ B x)
    (law : ∀ᶠ y in 𝓝 x,fderiv ℝ Q y (Y.field y)=Q y+B y)
    (blaw : fderiv ℝ B x (Y.field x)=B x+E x)
    (vel : Y.field x=R+ω • P) (rotR : Y.rotation R=ω • P) (rotP : Y.rotation P=ω • W) :
    scalarHessian Q x R R=B x+E x-2*ω*fderiv ℝ B x P-ω*fderiv ℝ Q x P+
      ω^2*(scalarHessian Q x P P+fderiv ℝ Q x W) := by
  have h:=coupled_euler_hessian Q B Y x R reg db law
  have k:=coupled_euler_hessian Q B Y x P reg db law
  have sym : scalarHessian Q x R P=scalarHessian Q x P R:=reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) R P
  simp only [vel,rotR,rotP,map_add,map_smul,smul_eq_mul,sym] at h k blaw
  linear_combination h-ω*k+blaw

/-- The measured Cartesian Laplacian on a unit source sphere is the round
angular Laplacian plus the radial contributions from both rotations. -/
theorem coupled_shell_laplacian (Q B E : V→ℝ) (Y : Generator 1) (q : V) (U : Mat) (ω θ φ : ℝ)
    (cen : Y.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (ns : Real.sin θ≠0)
    (reg : ContDiffAt ℝ 2 Q (shellPoint q U 1 θ φ)) (br : ContDiffAt ℝ 2 B (shellPoint q U 1 θ φ))
    (law : ∀ᶠ y in 𝓝 (shellPoint q U 1 θ φ),fderiv ℝ Q y (Y.field y)=Q y+B y)
    (blaw : let x:=shellPoint q U 1 θ φ;fderiv ℝ B x (Y.field x)=B x+E x) :
    let x:=shellPoint q U 1 θ φ;let f:=fun s t=>Q (shellPoint q U 1 s t);let b:=fun t=>B (shellPoint q U 1 θ t)
    shearLaplacian Q x=deriv (deriv (fun s=>f s φ)) θ+Real.cos θ/Real.sin θ*deriv (fun s=>f s φ) θ+
      ((Real.sin θ)^2)⁻¹*deriv (deriv (f θ)) φ+2*Q x+3*B x+E x-
      3*ω*deriv (f θ) φ-2*ω*deriv b φ+ω^2*deriv (deriv (f θ)) φ := by
  let L:=(1:ℝ) • Cartesian.linear U
  let e:=polarDirections θ φ
  let R:=L (e 0);let M:=L (e 1);let A:=L (e 2)
  let S:=Real.sin θ;let C:=Real.cos θ
  let P:=L (S • e 2);let W:=L (-(S^2) • e 0-(S*C) • e 1)
  let x:=q+R;let g:=fderiv ℝ Q x;let h:=fderiv ℝ B x;let H:=scalarHessian Q x
  have pt (s t : ℝ) : shellPoint q U 1 s t=q+L (polarDirections s t 0):=by simp [shellPoint,L,Cartesian.linear_apply]
  simp only [pt] at reg br law blaw ⊢
  have vr : Y.rotation R=ω • P:=by rw [show R=L (e 0) from rfl,shell_rotation_read Y U 1 ω ort det spin,(polar_spin_actions θ φ).1]
  have vp : Y.rotation P=ω • W:=by rw [show P=L (S • e 2) from rfl,shell_rotation_read Y U 1 ω ort det spin,(polar_spin_actions θ φ).2]
  have vel : Y.field x=R+ω • P:=by rw [proper_centered_velocity Y q x cen,show x-q=R by simp [x],vr]
  have radial:=coupled_radial_hessian Q B E Y x R P W ω reg (br.differentiableAt (by decide)) law blaw vel vr vp
  have eu:=law.self_of_nhds
  change g (Y.field x)=Q x+B x at eu
  rw [vel,map_add,map_smul,smul_eq_mul] at eu
  obtain ⟨t1,t2⟩:=shell_meridian_derivatives Q q L θ φ reg
  obtain ⟨a1,a2⟩:=shell_azimuth_derivatives Q q L θ φ reg
  have b1:=(shell_azimuth_derivatives B q L θ φ br).1
  rw [t2,t1,a2,a1,b1]
  have tr:=shell_trace Q x U 1 θ φ ort reg
  change H R R+H M M+H A A=1^2*shearLaplacian Q x at tr
  have hp : H P P=S^2*H A A:=by simp [P,A,map_smul,smul_eq_mul,pow_two,mul_assoc]
  have hw : g W= -(S^2)*g R-S*C*g M:=by simp [W,R,M,smul_eq_mul]
  change H R R=B x+E x-2*ω*h P-ω*g P+ω^2*(H P P+g W) at radial
  change shearLaplacian Q x=H M M-g R+C/S*g M+(S^2)⁻¹*(H P P+g W)+2*Q x+3*B x+E x-3*ω*g P-2*ω*h P+ω^2*(H P P+g W)
  rw [one_pow,one_mul] at tr
  rw [←tr,radial,hp,hw,show g R=Q x+B x-ω*g P by linarith only [eu]]
  field_simp [show S≠0 from ns];ring

end
end Ericksen.Plane.Dilation
