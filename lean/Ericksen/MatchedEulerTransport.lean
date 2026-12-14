import Ericksen.RegularSphereWorkSign
import Ericksen.RelatedFieldBracket

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Every Cartesian cofactor entry has one continuous derivative at a C² mark. -/
theorem cartesian_cofactor_regular {F : V→V} {x : V} (reg : ContDiffAt ℝ 2 F x) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun y=>(chartJac F y).adjugate i j) x := by
  have entry (a b : Fin 3) : ContDiffAt ℝ 1 (fun y=>chartJac F y a b) x:=
    ((contDiffAt_pi.mp reg a).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_three,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
    repeat first | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.neg | apply ContDiffAt.mul | exact entry _ _

/-- The actual Piola pullback of the target Euler field is C¹ near each C² mark. -/
theorem piola_euler_regular (F : V→V) (p x : V) (reg : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (piolaFlux F (fun y=>y-p)) x := by
  apply contDiffAt_pi.mpr;intro i
  change ContDiffAt ℝ 1 (fun y=>∑ j,(chartJac F y).adjugate i j*(F y j-p j)) x
  exact ContDiffAt.sum fun j _=>(cartesian_cofactor_regular reg i j).mul (((contDiffAt_pi.mp reg j).of_le (by decide)).sub contDiffAt_const)

/-- The mismatch field is C¹ without needing a local inverse as an input. -/
theorem euler_mismatch_regular (F : V→V) (q p x : V) (reg : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (eulerMismatchField F q p) x :=
  (contDiffAt_id.sub contDiffAt_const).sub (piola_euler_regular F p x reg)

/-- Local unit determinant makes the pulled-back Euler field commute with
the common similarity. This uses the matching law as a germ in both bracket slots. -/
theorem piola_euler_transport (F : V→V) (Y D : Generator 1) (p x : V) (cd : D.field p=0)
    (reg : ContDiffAt ℝ 2 F x) (vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1)
    (law : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (Y.field y)=D.field (F y)) :
    let B:=piolaFlux F (fun y=>y-p)
    fderiv ℝ B x (Y.field x)=B x+Y.rotation (B x) := by
  intro B
  have br : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (B y)=F y-p:=by
    filter_upwards [reg.eventually (by norm_num),vol] with y ry vy
    have df:=ry.differentiableAt (by decide)
    rw [←mat_action,←chartJac_eq df];change (chartJac F y).mulVec ((chartJac F y).adjugate.mulVec (F y-p))=_
    rw [mulVec_mulVec,mul_adjugate,vy,one_smul,one_mulVec]
  have h:=bracket_of_related_fields F Y.field B D.field (fun y=>y-p) x reg (similarity_field_derivative Y x).differentiableAt
    ((piola_euler_regular F p x reg).differentiableAt le_rfl) (similarity_field_derivative D _).differentiableAt (differentiableAt_id.sub_const p) law br
  have ed : HasFDerivAt (fun y : V=>y-p) (ContinuousLinearMap.id ℝ V) (F x):=(hasFDerivAt_id _).sub_const p
  rw [ed.fderiv,(similarity_field_derivative D _).fderiv,(similarity_field_derivative Y _).fderiv,
    proper_centered_velocity D p _ cd] at h
  simp only [one_smul,ContinuousLinearMap.id_apply,ContinuousLinearMap.add_apply,sub_self] at h
  have df:=reg.differentiableAt (by decide)
  rw [←mat_action,←chartJac_eq df] at h
  have inj:=(Matrix.mulVec_injective_iff_isUnit (A:=chartJac F x)).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (vol.self_of_nhds ▸ isUnit_one))
  exact sub_eq_zero.mp (inj (h.symm.trans (mulVec_zero _).symm))

/-- The derivative of Z along the common similarity is the sum of Z and
its source spin. Equivalently their Cartesian Lie bracket vanishes. -/
theorem euler_mismatch_transport (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (reg : ContDiffAt ℝ 2 F x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1)
    (law : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (Y.field y)=D.field (F y)) :
    let Z:=eulerMismatchField F q p
    fderiv ℝ Z x (Y.field x)=Z x+Y.rotation (Z x) := by
  let B:=piolaFlux F (fun y=>y-p)
  have a:=piola_euler_transport F Y D p x cd reg vol law
  change fderiv ℝ B x (Y.field x)=B x+Y.rotation (B x) at a
  have b:=(piola_euler_regular F p x reg).differentiableAt le_rfl
  change fderiv ℝ (fun y=>(y-q)-B y) x (Y.field x)=((x-q)-B x)+Y.rotation ((x-q)-B x)
  have ed : HasFDerivAt (fun y : V=>y-q) (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id _).sub_const q
  have bz : HasFDerivAt B (fderiv ℝ B x) x:=b.hasFDerivAt
  rw [(ed.sub bz).fderiv,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,a,proper_centered_velocity Y q x cy];simp only [map_sub];abel

end
end Ericksen.Plane.Dilation
