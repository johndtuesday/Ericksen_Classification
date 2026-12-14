import Ericksen.MixedOrbitFrame
import Ericksen.RegularCylinderFamilyReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Rewrite the planar member of a mixed orbit pair in the ordinary radius,
angle, and height of the cylindrical member. A single Euclidean pose puts
the planar map into the triangular coordinates of the listed Family 2. -/
theorem mixed_orbit_planar_coordinates {o A B : V} (ind : crossProduct A B≠0)
    (r k d a b : ℝ) (live : k*b-d*a≠0) :
    ∃ (h : Motion) (α β γ : ℝ) (nz : α*β≠0),h.Q.det=1 ∧ ∀ v : V,
      planeOrbitMap o A B (cylinderRateCoordinates r k d a b v)=h.act ((Family.cylinderPlane α β γ nz).current v) := by
  let n:=crossProduct A B;let D:=k*b-d*a
  let M:=(D/dot n n) • n
  let U:=(b/D) • A+(-a/D) • B
  let W:=(-d/D) • A+(k/D) • B
  have nn : dot n n≠0:=fun h=>ind (dotProduct_self_eq_zero.mp h)
  have cross : crossProduct U W=D⁻¹ • n:=by
    dsimp only [U,W];simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.map_add₂,map_add,map_smul,LinearMap.map_smul₂,cross_self,smul_zero,zero_add,add_zero,smul_smul]
    rw [←cross_anticomm A B,smul_neg,←neg_smul,←add_smul]
    congr 1;dsimp [D];field_simp [live];ring
  have na : dotProduct n A=0:=(dotProduct_comm ..).trans (dot_self_cross ..)
  have nb : dotProduct n B=0:=(dotProduct_comm ..).trans (dot_cross_self ..)
  have perp (s t : ℝ) : dot M (s • A+t • B)=0:=by
    change dotProduct ((D/dot n n) • n) _=0
    rw [smul_dotProduct,dotProduct_add,dotProduct_smul,dotProduct_smul,na,nb,smul_zero,smul_zero,add_zero,smul_zero]
  have det : dot M (crossProduct U W)=1:=by
    rw [cross];change dotProduct ((D/dot n n) • n) (D⁻¹ • n)=1
    rw [smul_dotProduct,dotProduct_smul,show dotProduct n n=dot n n from rfl]
    simp only [smul_eq_mul];field_simp [show D≠0 from live,nn]
  obtain ⟨S,α,β,γ,orth,pr,nz,mcol,ucol,wcol⟩:=mixed_orbit_frame (M:=M) (U:=U) (V':=W) (perp _ _) (perp _ _) det
  let h : Motion:=⟨S,orth,o-(r^2/2) • M⟩
  refine ⟨h,α,β,γ,nz,pr,fun v=>?_⟩
  have e : planeOrbitMap o A B (cylinderRateCoordinates r k d a b v)=
      o-(r^2/2) • M+((v 0)^2/2) • M+v 1 • U+v 2 • W:=by
    ext i;dsimp [planeOrbitMap,cylinderRateCoordinates,M,U,W,n,D];ring
  have vec : (Family.cylinderPlane α β γ nz).current v=
      (α*(v 0)^2/2) • (basisVector 0 : V)+(β*v 1) • basisVector 1+(v 2/(α*β)+γ*v 1) • basisVector 2:=by
    ext i;fin_cases i <;> simp (config:={decide:=true}) [Family.current,basisVector]
  rw [e,Motion.act,vec,mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul]
  change _= _ + (o-(r^2/2) • M)
  rw [mcol,ucol,wcol]
  ext i;dsimp [h];ring
end
end Ericksen.Variable
