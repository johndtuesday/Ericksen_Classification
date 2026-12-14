import Ericksen.OrbitNormalColumn
import Ericksen.F3Chart

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- At every nonaxis mark there is a single proper cylindrical frame with
zero marked angle and height, and with origin on the specified spatial axis. -/
theorem marked_cylindrical_pose {Z C z : V} (unit : dot Z Z=1) (live : cylinderTurn Z C z≠0) :
    ∃ (g : Motion) (r : ℝ),0<r ∧ g.Q.det=1 ∧ g.Q.mulVec (basisVector 2)=Z ∧
      cylinderTurn Z C g.offset=0 ∧ g.act (cyl r 0 0)=z := by
  let w:=cylinderTurn Z C z;let r:=normRadius w;let T:=r⁻¹ • w
  have pr : 0<r:=(radial_length_square _).2.2 live
  have tu : dotProduct T T=1:=by
    change dotProduct (r⁻¹ • w) (r⁻¹ • w)=1
    rw [smul_dotProduct,dotProduct_smul,show dotProduct w w=r^2 from (radial_length_square _).2.1.symm]
    simp only [smul_eq_mul];field_simp [pr.ne'];ring
  have tz : dotProduct T Z=0:=by
    rw [show T=r⁻¹ • w from rfl,smul_dotProduct,dotProduct_comm w Z,show dotProduct Z w=0 from dot_self_cross ..,smul_zero]
  obtain ⟨S,ort,det,te,ze⟩:=rotation_frame_of_pair T Z tu unit tz
  let O:=C+dot Z (z-C) • Z
  have cent : cylinderTurn Z C O=0:=by simp [cylinderTurn,O,map_smul,cross_self]
  have first : S.mulVec (basisVector 0)=crossProduct T Z:=by rw [←basis_cyclic_products.1,←proper_cross_image S ort det,te,ze]
  have rT : r • T=w:=by rw [show T=r⁻¹ • w from rfl,smul_smul,mul_inv_cancel₀ pr.ne',one_smul]
  have ray : cyl r 0 0=r • (basisVector 0 : V):=by ext i;fin_cases i <;> simp (config:={decide:=true}) [cyl,basisVector]
  refine ⟨⟨S,ort,O⟩,r,pr,det,ze,cent,?_⟩
  change S.mulVec (cyl r 0 0)+O=z
  rw [ray,mulVec_smul,first,←LinearMap.smul_apply,←map_smul,rT,←cross_anticomm Z w,
    show w=crossProduct Z (z-C) from rfl,orbit_cross_triple,unit,one_smul];dsimp [O];abel

/-- In proper cylindrical parameters the three actual spatial columns are the
radial unit direction, the angular field, and the constant axis direction.
The angular–axial area vector is the radius times the first column. -/
theorem posed_cylindrical_columns (g : Motion) {Z C : V} (proper : g.Q.det=1)
    (axis : g.Q.mulVec (basisVector 2)=Z) (center : cylinderTurn Z C g.offset=0) (q : V) :
    let X:=g.act ∘ F3.source;let y:=X q;let W:=cylinderTurn Z C y
    fderiv ℝ X q (basisVector 1)=W ∧ fderiv ℝ X q (basisVector 2)=Z ∧
    crossProduct W Z=q 0 • fderiv ℝ X q (basisVector 0) ∧ dot W W=(q 0)^2 := by
  let Y:=F3.source q
  let w:=crossProduct (basisVector 2 : V) Y
  have W : cylinderTurn Z C (g.act Y)=g.Q.mulVec w:=by
    change crossProduct Z (g.Q.mulVec Y+g.offset-C)=_
    rw [show g.Q.mulVec Y+g.offset-C=g.Q.mulVec Y+(g.offset-C) by abel,map_add,show crossProduct Z (g.offset-C)=0 from center,add_zero,←axis,proper_cross_image _ g.orthogonal proper]
  have jacF := F3.source_jac q
  have col (i : Fin 3) : fderiv ℝ (g.act ∘ F3.source) q (basisVector i)=g.Q.mulVec ((jac F3.source q).mulVec (basisVector i)) := by
    rw [fderiv_comp q (g.act_deriv _).differentiableAt ((F3.source_smooth q).differentiableAt le_rfl),(g.act_deriv _).fderiv,ContinuousLinearMap.comp_apply,Cartesian.linear_apply,mat_action]
  have entries : (jac F3.source q).mulVec (basisVector 1)=w ∧ (jac F3.source q).mulVec (basisVector 2)=basisVector 2 ∧
      crossProduct w (basisVector 2)=q 0 • (jac F3.source q).mulVec (basisVector 0) := by
    rw [jacF];refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
      simp (config:={decide:=true}) [F3.rotation,F3.scaleColumns,Y,w,F3.source,cyl,cross_apply,mulVec,mul_apply,dotProduct,basisVector,Fin.sum_univ_three] <;> ring
  dsimp only
  refine ⟨(col 1).trans ((congrArg g.Q.mulVec entries.1).trans W.symm),(col 2).trans ((congrArg g.Q.mulVec entries.2.1).trans axis),?_,?_⟩
  · change crossProduct (cylinderTurn Z C (g.act Y)) Z=_
    rw [W,←axis,proper_cross_image _ g.orthogonal proper,entries.2.2,mulVec_smul,col]
  · change dot (cylinderTurn Z C (g.act Y)) (cylinderTurn Z C (g.act Y))=_
    rw [W,motion_column_pair];simp (config:={decide:=true}) [w,Y,F3.source,cyl,basisVector,cross_apply,dot,Fin.sum_univ_three]
    linear_combination (q 0)^2*(Real.sin_sq_add_cos_sq (q 1))
end
end Ericksen.Variable
