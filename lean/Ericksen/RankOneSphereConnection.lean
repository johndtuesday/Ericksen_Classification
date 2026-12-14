import Ericksen.PureDilationRankExclusion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On a noncritical sphere germ with zero transverse speed derivative,
the gradient lines are geodesics. The remaining connection coefficient
is constant transversally and satisfies Xβ = −1−β² longitudinally. -/
theorem rank_one_sphere_connection {F : V → V} (p q x : V) (S : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : ∀ᶠ z in 𝓝 x,materialSpherePoisson F p q S z)
    (transverse : along (sphereField (pullMetric F) p 1) (coneSpeed (pullMetric F) p) =ᶠ[𝓝 x] fun _=>0) :
    let T:=pullMetric F;let X:=sphereField T p 0;let Y:=sphereField T p 1
    let α:=sphereConnection T p 0;let β:=sphereConnection T p 1
    (α =ᶠ[𝓝 x] fun _=>0) ∧ along X β x= -1-(β x)^2 ∧ along Y β x=0 := by
  intro T X Y α β
  let v:=coneSpeed T p;let u:=coneReading T p;let P:=fun z=>S-6*u z
  let a:=along X v;let b:=along Y v
  have mt:=cone_pull_metric_regular reg
  have R:=cone_frame_regular T p x hr hv mt
  have nearV:=R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)
  have pair : ∀ᶠ z in 𝓝 x,b z=v z*α z ∧ a z=P z-v z*β z := by
    filter_upwards [reg.eventually (by norm_num),eventually_eventually_nhds.mpr eu,po,nearV,
      (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)] with z rg e law vz rz
    exact physical_sphere_connection p q z S rz vz rg e law
  have zeroA : α =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [pair,transverse,nearV] with z h bz vz
    exact (mul_eq_zero.mp (h.1.symm.trans bz)).resolve_left vz.ne'
  have zeroD (H : V → ℝ) (Z : V → V) (van : H =ᶠ[𝓝 x] fun _=>0) : along Z H x=0 := by
    simp [along,van.fderiv_eq]
  have gauss:=sphere_gauss_equation T p x hr hv mt
  change along X β x-along Y α x= -1-(α x)^2-(β x)^2 at gauss
  rw [zeroD α Y zeroA,zeroA.self_of_nhds] at gauss
  refine ⟨zeroA,by simpa using gauss,?_⟩
  have comm : along X b x-along Y a x= -α x*a x-β x*b x:=sphere_scalar_commutes T p x hr hv mt v R.2.2.1
  have bz : b x=0:=transverse.self_of_nhds
  rw [zeroD b X transverse,zeroA.self_of_nhds,bz] at comm
  have ya : along Y a x=0:=by simpa using comm
  have dv:=R.2.2.1.differentiableAt (by decide)
  have du:=R.1.differentiableAt (by decide)
  have dβ:=(sphere_connection_regular T p x hr hv mt 1).2
  have dP : DifferentiableAt ℝ P x:=(differentiableAt_const S).sub ((differentiableAt_const (6:ℝ)).mul du)
  have yp : along Y P x=0 := by
    change fderiv ℝ (fun z=>S-6*u z) x (Y x)=_
    rw [fderiv_const_sub,fderiv_const_mul du]
    change -(6*along Y u x)=0
    rw [(sphere_reading_rates p q x hr hv reg eu).2];ring
  rw [Tilt.along_eq (pair.mono fun _ h=>h.2)] at ya
  change fderiv ℝ (fun z=>P z-v z*β z) x (Y x)=0 at ya
  rw [fderiv_sub dP (dv.mul dβ)] at ya
  change along Y P x-along Y (fun z=>v z*β z) x=0 at ya
  rw [yp,Tilt.along_product Y dv dβ,show along Y v x=0 from bz] at ya
  exact (mul_eq_zero.mp (show v x*along Y β x=0 by linarith)).resolve_left hv.ne'

end
end Ericksen.Plane.Dilation
