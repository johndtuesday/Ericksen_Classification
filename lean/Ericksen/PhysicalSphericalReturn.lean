import Ericksen.SphericalPositiveRadius

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Original isochoricity gives unit inverse Jacobian on a target neighborhood
of the physical image of the marked source point. -/
theorem based_isochoric_inverse_volume {c : Chart} (iso : isochoric c) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),(jac (inverseCoord c) y).det=1 := by
  let z:=placed c c.base.coords
  have hz : z∈c.target:=c.mapsTo _ c.hasBase
  have back : inverseCoord c z=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  obtain ⟨N,op,base,_,one⟩:=iso
  have lim : Tendsto (inverseCoord c) (𝓝 z) (𝓝 c.base.coords):=by
    rw [←back];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).continuousAt.tendsto
  filter_upwards [lim.eventually (op.mem_nhds base),c.openTarget.mem_nhds hz] with y hy mem
  have vol : (jac (placed c) (inverseCoord c y)).det=1:=one _ hy
  have inv:=congrArg Matrix.det (chart_forward_inverse_matrix c mem)
  simpa only [det_mul,vol,one_mul,det_one] using inv

/-- Inverting the positive-radius spherical correspondence gives the actual
placement near the original material mark, in the cube-root convention of F4. -/
theorem based_spherical_forward_form {c : Chart} {C : V} (iso : isochoric c)
    (off : placed c c.base.coords≠C)
    (action : inverseRulerAction c (placed c c.base.coords) (fun φ => φ.Q.det=1 ∧ φ.act C=C)) :
    ∃ (D : V) (P : Mat) (K : ℝ),P.transpose*P=1 ∧ ∀ᶠ X in 𝓝 c.base.coords,
      let R:=normRadius (X-D)
      0<R ∧ 0<P.det*R^3+K ∧ placed c X=C+(F4.radius P.det K R/R) • P.mulVec (X-D) := by
  let z:=placed c c.base.coords
  have hz : z∈c.target:=c.mapsTo _ c.hasBase
  obtain ⟨D,Q,a,orth,det,sa,form⟩:=physical_spherical_inverse_orbit hz off action
  have volume:=spherical_volume_equation det sa (form.mono fun _ h=>h.2) (based_isochoric_inverse_volume iso)
  obtain ⟨B,cube⟩:=signed_spherical_cube off sa volume
  obtain ⟨M,om,sign,cor⟩:=spherical_positive_inverse off orth det sa.continuousAt form cube
  refine ⟨D,M.transpose,-B,by simpa only [transpose_transpose] using mul_eq_one_comm.mp om,?_⟩
  have lim : Tendsto (placed c) (𝓝 c.base.coords) (𝓝 z):=(c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt.tendsto
  filter_upwards [lim.eventually cor,c.openSource.mem_nhds c.hasBase] with X h hx
  let y:=placed c X;let r:=normRadius (y-C);let R:=normRadius (X-D)
  have back : inverseCoord c y=X:=congrArg Material.coords (c.leftInv _ hx)
  change 0<r ∧ 0<normRadius (inverseCoord c y-D) ∧
    normRadius (inverseCoord c y-D)^3=M.det*(r^3+B) ∧
    inverseCoord c y-D=(normRadius (inverseCoord c y-D)/r) • M.mulVec (y-C) at h
  rw [back] at h
  obtain ⟨pr,pR,vol,rad⟩:=h
  obtain ⟨pos,root⟩:=spherical_forward_radius sign pr vol
  have pull:=congrArg M.transpose.mulVec rad
  rw [mulVec_smul,mulVec_mulVec,om,one_mulVec] at pull
  have cancel : r/R*(R/r)=1 := by field_simp [pr.ne',pR.ne']
  refine ⟨pR,by simpa only [det_transpose,sub_eq_add_neg] using pos,?_⟩
  change y=C+(F4.radius M.transpose.det (-B) R/R) • M.transpose.mulVec (X-D)
  rw [det_transpose,root,pull,smul_smul,cancel,one_smul];abel
end
end Ericksen.Variable
