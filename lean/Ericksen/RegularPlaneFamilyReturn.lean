import Ericksen.PhysicalOrbitModels
import Ericksen.NetAffineAlternative

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The three constant columns of a planar signed-area chart form a
unit-determinant matrix, including its transverse column. -/
theorem planar_orbit_matrix {A B : V} (ind : crossProduct A B≠0) :
    ∃ M : Mat,M.det=1 ∧ ∀ o q : V,planeOrbitMap o A B q=M.mulVec q+o := by
  let n:=crossProduct A B
  have nn : dot n n≠0:=fun h=>ind (dotProduct_self_eq_zero.mp h)
  let M:Mat:=Matrix.transpose (![(dot n n)⁻¹ • n,A,B] : Mat)
  refine ⟨M,?_,fun o q=>?_⟩
  · change (Matrix.transpose (![(dot n n)⁻¹ • n,A,B] : Mat)).det=1
    rw [det_transpose,←triple_product_eq_det,smul_dotProduct,smul_eq_mul,show dotProduct n (crossProduct A B)=dot n n from rfl,inv_mul_cancel₀ nn]
  · ext i;simp [M,planeOrbitMap,n,mulVec,dotProduct,Fin.sum_univ_three];ring

/-- If both sides of a common marked orbit chart are planar, the physical
forward placement is a listed unit-determinant affine map. -/
theorem planar_models_listed {c : Chart} {o u A B P R : V} (iso : isochoric c)
    (ab : crossProduct A B≠0) (pr : crossProduct P R≠0) (mark : planeOrbitMap o A B 0=c.base.coords)
    (agree : ∀ᶠ q in 𝓝 (0:V),placed c (planeOrbitMap o A B q)=planeOrbitMap u P R q) :
    ∃ (M : Mat) (v : V) (unit : M.det=1),listedFamily c (.affine M v unit) := by
  obtain ⟨M,det,mm⟩:=planar_orbit_matrix ab
  obtain ⟨H,_,hh⟩:=planar_orbit_matrix pr
  have o₀ : o=c.base.coords:=by simpa only [mm,mulVec_zero,zero_add] using mark
  let L:=Cartesian.linear (H*M⁻¹)
  let t (x:V):=M⁻¹.mulVec (x-o)
  have zero : t c.base.coords=0:=by simp [t,←o₀]
  have lim : Tendsto t (𝓝 c.base.coords) (𝓝 0):=zero ▸ ((Cartesian.linear M⁻¹).continuous.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
  apply Ericksen.OneTwist.net_affine_listed iso (A:=L) (b:=u-L o)
  filter_upwards [lim.eventually agree] with x eq
  have back : planeOrbitMap o A B (t x)=x:=by
    rw [mm]
    change M.mulVec (M⁻¹.mulVec (x-o))+o=x
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (det ▸ isUnit_one),one_mulVec,sub_add_cancel]
  change placed c (planeOrbitMap o A B (t x))=planeOrbitMap u P R (t x) at eq
  rw [back,hh] at eq
  refine eq.trans ?_
  change H.mulVec (M⁻¹.mulVec (x-o))+u=(H*M⁻¹).mulVec x+(u-(H*M⁻¹).mulVec o)
  rw [mulVec_mulVec,mulVec_sub];abel
end
end Ericksen.Variable
