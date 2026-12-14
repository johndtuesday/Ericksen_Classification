import Ericksen.OrbitNormalColumn
import Ericksen.NetAffineAlternative

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The two action columns and their nonzero cross product determine a
linear map on all three Cartesian directions. -/
theorem orbit_frame_ext {J L : V→L[ℝ]V} {a b : V} (nz : crossProduct a b≠0)
    (one : J a=L a) (two : J b=L b) (three : J (crossProduct a b)=L (crossProduct a b)) : J=L := by
  let n:=crossProduct a b
  let M : Mat:=Matrix.transpose (![n,a,b] : Mat)
  have live : M.det≠0:=by
    rw [show M=Matrix.transpose (![n,a,b] : Mat) from rfl,det_transpose,←triple_product_eq_det]
    exact fun h=>nz (dotProduct_self_eq_zero.mp h)
  have onto:=Matrix.mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr live))
  ext x : 1
  obtain ⟨u,rfl⟩:=onto x
  have e : M.mulVec u=u 0 • n+u 1 • a+u 2 • b:=by
    ext i;simp [M,mulVec,dotProduct,Fin.sum_univ_three];ring
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,map_add,map_add,map_smul,map_smul,map_smul,one,two,show J n=L n from three]

/-- Constant inverse derivative on a physical target germ yields one
unit-determinant affine family for the original marked isochoric placement. -/
theorem affine_return_of_inverse_derivative {c : Chart} (iso : isochoric c) {J : V→L[ℝ]V}
    (constant : ∀ᶠ y in 𝓝 (placed c c.base.coords), fderiv ℝ (inverseCoord c) y=J) :
    ∃ (M : Mat) (v : V) (unit : M.det=1),listedFamily c (.affine M v unit) := by
  let f:=placed c;let z:=f c.base.coords;let K:=jac (inverseCoord c) z;let M:=jac f c.base.coords
  have lim : Tendsto f (𝓝 c.base.coords) (𝓝 z):=(c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt.tendsto
  have mats : ∀ᶠ y in 𝓝 z,jac (inverseCoord c) y=K:=by
    filter_upwards [constant] with y h
    ext i j;change fderiv ℝ (inverseCoord c) y (basisVector j) i=fderiv ℝ (inverseCoord c) z (basisVector j) i;rw [h,constant.self_of_nhds]
  have inv (x : V) (hx : x∈c.source) : jac f x*jac (inverseCoord c) (f x)=1:=by
    have h:=chart_forward_inverse_matrix c (c.mapsTo _ hx)
    change jac f (inverseCoord c (f x))*jac (inverseCoord c) (f x)=1 at h
    simpa only [show inverseCoord c (f x)=x from congrArg Material.coords (c.leftInv _ hx)] using h
  have mk : M*K=1:=inv _ c.hasBase
  have localEq:=Ericksen.Repeated.ruling_zero_derivative_constant (f:=fun x=>f x-Cartesian.linear M x) (x:=c.base.coords) (by
    filter_upwards [lim.eventually mats,c.openSource.mem_nhds c.hasBase] with x h hx
    have im:=inv x hx
    rw [h] at im
    have same : jac f x=M:=by
      calc jac f x=jac f x*(K*M) := by rw [mul_eq_one_comm.mp mk,mul_one]
           _ = M := by rw [←Matrix.mul_assoc,im,one_mul]
    have equ : fderiv ℝ f x=Cartesian.linear M:=by
      ext w : 1;rw [←mat_action,same,Cartesian.linear_apply]
    have df : DifferentiableAt ℝ f x:=(c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by decide)
    simpa only [equ,sub_self] using df.hasFDerivAt.sub (Cartesian.linear M).hasFDerivAt)
  apply Ericksen.OneTwist.net_affine_listed iso (A:=Cartesian.linear M) (b:=f c.base.coords-Cartesian.linear M c.base.coords)
  exact localEq.mono fun x eq=>by
    change f x-Cartesian.linear M x=f c.base.coords-Cartesian.linear M c.base.coords at eq
    change f x=Cartesian.linear M x+(f c.base.coords-Cartesian.linear M c.base.coords)
    rw [←eq];abel

/-- The plane-to-plane alternative of B.5. Two measured constant tangent
columns, unit volume, and vanishing mixed normal–tangent entries determine
the remaining inverse derivative, hence an actual affine member at the base. -/
theorem plane_plane_physical_affine {c : Chart} {A B U V' : V} (iso : isochoric c) (nz : crossProduct A B≠0)
    (columns : ∀ᶠ y in 𝓝 (placed c c.base.coords), let J:=fderiv ℝ (inverseCoord c) y
      J A=U ∧ J B=V' ∧ dot (J (crossProduct A B)) U=0 ∧ dot (J (crossProduct A B)) V'=0) :
    ∃ (M : Mat) (v : V) (unit : M.det=1),listedFamily c (.affine M v unit) := by
  let z:=placed c c.base.coords;let J:=fderiv ℝ (inverseCoord c) z
  have ni:=independent_velocity_image _ (inverse_coord_derivative_injective c (c.mapsTo _ c.hasBase)) nz
  change crossProduct (fderiv ℝ (inverseCoord c) (placed c c.base.coords) A) (fderiv ℝ (inverseCoord c) (placed c c.base.coords) B)≠0 at ni
  rw [columns.self_of_nhds.1,columns.self_of_nhds.2.1] at ni
  have fixed : ∀ᶠ y in 𝓝 z,let L:=fderiv ℝ (inverseCoord c) y; L A=U ∧ L B=V' ∧
      L (crossProduct A B)=(dot (crossProduct A B) (crossProduct A B)/dot (crossProduct U V') (crossProduct U V')) • crossProduct U V' := by
    filter_upwards [columns,based_isochoric_inverse_volume iso] with y h one
    refine ⟨h.1,h.2.1,?_⟩
    simpa only [h.1,h.2.1] using normal_column_from_area (a:=A) (b:=B) one (by simpa only [h.1,h.2.1] using ni)
      (by simpa only [h.1] using h.2.2.1) (by simpa only [h.2.1] using h.2.2.2)
  apply affine_return_of_inverse_derivative iso (J:=J)
  exact fixed.mono fun _ h=>orbit_frame_ext nz (h.1.trans fixed.self_of_nhds.1.symm)
    (h.2.1.trans fixed.self_of_nhds.2.1.symm) (h.2.2.trans fixed.self_of_nhds.2.2.symm)
end
end Ericksen.Variable
