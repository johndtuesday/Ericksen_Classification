import Ericksen.SphericalInverseOrbit
import Ericksen.RegularDirectorVolume
import Ericksen.RulingAffineGerm

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The Cartesian Jacobian of a radial multiplier is its isotropic tangential
part plus one axial rank-one term. This identity uses squared radius as argument. -/
theorem spherical_radial_jacobian (C y : V) {a : ℝ→ℝ} (da : DifferentiableAt ℝ a (dot (y-C) (y-C))) :
    let t := fun x : V=>dot (x-C) (x-C)
    jac (fun x=>a (t x) • (x-C)) y=axialTensor (a (t y)) (2*deriv a (t y)) (y-C) := by
  let t:=fun x : V=>dot (x-C) (x-C)
  obtain ⟨st,dt,_⟩:=spherical_squared_radius C
  have d := (da.hasDerivAt.comp_hasFDerivAt y ((st.differentiable (by decide) y).hasFDerivAt)).smul ((hasFDerivAt_id y).sub_const C)
  ext i j
  change fderiv ℝ (fun x=>a (t x) • (x-C)) y (basisVector j) i=_
  rw [show fderiv ℝ (fun x=>a (t x) • (x-C)) y=_ from d.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.one_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [dt,axialTensor,t,basisVector,dot,dotProduct,eq_comm]
  have kd : fderiv ℝ (fun x : V=>∑ k,(x k-C k)*(x k-C k)) y (basisVector j)=2*(y j-C j) := by simpa [dot,dotProduct,basisVector] using dt y (basisVector j)
  rw [kd];ring

/-- A physical radial germ with unit inverse volume satisfies the scalar
Jacobian equation at every nearby squared radius attained by a particle. -/
theorem spherical_volume_equation {f : V→V} {C D z : V} {Q : Mat} {a : ℝ→ℝ}
    (det : Q.det=1) (sa : ContDiffAt ℝ ∞ a (dot (z-C) (z-C)))
    (form : ∀ᶠ y in 𝓝 z, f y=D+a (dot (y-C) (y-C)) • Q.mulVec (y-C))
    (vol : ∀ᶠ y in 𝓝 z,(jac f y).det=1) :
    ∀ᶠ y in 𝓝 z,let t:=dot (y-C) (y-C); a t^2*(a t+2*t*deriv a t)=1 := by
  let t:=fun y:V=>dot (y-C) (y-C)
  let g:=fun y : V=>a (t y) • (y-C)
  have st:= (spherical_squared_radius C).1
  have da := st.continuous.continuousAt.tendsto (x:=z) |>.eventually ((sa.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide))
  filter_upwards [eventually_eventually_nhds.mpr form,vol,da] with y eq volume smooth
  have ad : DifferentiableAt ℝ a (t y):=smooth.differentiableAt (by decide)
  have dg : DifferentiableAt ℝ g y := (ad.comp y (st.differentiable (by decide) y)).smul (differentiableAt_id.sub_const _)
  let M:=fun v : V=>D+Q.mulVec v
  have dm : HasFDerivAt M (Cartesian.linear Q) (g y):=by
    simpa only [M,Cartesian.linear_apply] using (Cartesian.linear Q).hasFDerivAt.const_add D (x:=g y)
  have e : f =ᶠ[𝓝 y] M ∘ g:=eq.mono fun x h=>by simpa [M,g,t,mulVec_smul] using h
  have matrix : jac f y=Q*jac g y := by
    ext i j
    change fderiv ℝ f y (basisVector j) i=_
    rw [e.fderiv_eq (𝕜:=ℝ),(dm.comp y dg.hasFDerivAt).fderiv]
    change (Cartesian.linear Q (fderiv ℝ g y (basisVector j))) i=_
    rw [Cartesian.linear_apply];rfl
  rw [matrix,det_mul,det,one_mul,show jac g y=_ from spherical_radial_jacobian C y ad,axial_tensor_determinant] at volume
  convert volume using 1 <;> ring

/-- Integrate the physical radial Jacobian equation on an actual neighborhood.
The signed material radius cubed differs from the current radius cubed by
one constant, even when the scalar radial multiplier is negative. -/
theorem signed_spherical_cube {C z : V} {a : ℝ→ℝ} (nz : z≠C)
    (sa : ContDiffAt ℝ ∞ a (dot (z-C) (z-C)))
    (volume : ∀ᶠ y in 𝓝 z,let t:=dot (y-C) (y-C); a t^2*(a t+2*t*deriv a t)=1) :
    ∃ B : ℝ,∀ᶠ y in 𝓝 z,let t:=dot (y-C) (y-C);(a t*Real.sqrt t)^3=(Real.sqrt t)^3+B := by
  let t:=fun y:V=>dot (y-C) (y-C)
  let H:=fun u : ℝ=>(a u^3-1)*(Real.sqrt u)^3
  have st := (spherical_squared_radius C).1
  have pos : 0<t z:=lt_of_le_of_ne (Finset.sum_nonneg (fun i _=>mul_self_nonneg ((z-C) i))) (Ne.symm (fun h=>nz (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h))))
  have lim : Tendsto t (𝓝 z) (𝓝 (t z)):=st.continuous.continuousAt.tendsto
  have const := Ericksen.Repeated.ruling_zero_derivative_constant (f:=H ∘ t) (x:=z) (by
    filter_upwards [lim.eventually (eventually_gt_nhds pos),volume,
      lim.eventually ((sa.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide))] with y yp eq ds
    let u:=t y
    have pu : 0<u:=yp
    have root:=Real.sq_sqrt pu.le
    have h := ((((ds.differentiableAt (by decide)).hasDerivAt.pow 3).sub_const 1).mul ((Real.hasDerivAt_sqrt pu.ne').pow 3))
    have dH : HasDerivAt H 0 u := by
      convert h using 1
      change 0=3*a u^2*deriv a u*(Real.sqrt u)^3+(a u^3-1)*(3*(Real.sqrt u)^2*(1/(2*Real.sqrt u)))
      field_simp [(Real.sqrt_pos.mpr pu).ne']
      change a u^2*(a u+2*u*deriv a u)=1 at eq
      linear_combination -3*(Real.sqrt u)^2*eq + (-6*a u^2*deriv a u*(Real.sqrt u)^2+3*a u^3-3)*root
    simpa using dH.comp_hasFDerivAt y ((st.differentiable (by decide) y).hasFDerivAt))
  exact ⟨H (t z),const.mono fun y eq=>by change H (t y)=H (t z) at eq; dsimp only;rw [←eq];dsimp [H,t];ring⟩
end
end Ericksen.Variable
