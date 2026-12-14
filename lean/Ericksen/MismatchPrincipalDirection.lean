import Ericksen.PrincipalProjectorFlux
import Ericksen.MixedPhysicalJetBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Along a principal direction the pulled-back Euclidean pairing uses
only the corresponding squared stretch. The second test vector is arbitrary. -/
theorem principal_derivative_pairing (F : V→V) (x e v : V) (d : ℝ) (df : DifferentiableAt ℝ F x)
    (eig : (pullMetric F x).mulVec e=d • e) :
    dot (fderiv ℝ F x e) (fderiv ℝ F x v)=d*dot e v := by
  have eq:=congrArg (fun a : V=>dotProduct v a) eig
  change dotProduct v (((chartJac F x).transpose*chartJac F x).mulVec e)=dotProduct v (d • e) at eq
  rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,chartJac_eq df,mat_action,mat_action,dotProduct_smul] at eq
  rw [dotProduct_comm] at eq
  simpa only [dot,smul_eq_mul,dotProduct_comm v e] using eq

/-- A locally constant squared stretch annihilates the contraction of
the placement Hessian with its image principal direction for every
source variation. The direction field itself may vary. -/
theorem principal_hessian_pairing_zero (F e : V→V) (x v : V) (d : ℝ)
    (reg : ContDiffAt ℝ 2 F x) (de : DifferentiableAt ℝ e x)
    (eig : ∀ᶠ z in 𝓝 x,(pullMetric F z).mulVec (e z)=d • e z) :
    dot (fderiv ℝ F x (e x)) (fderiv ℝ (fderiv ℝ F) x v (e x))=0 := by
  let a:=fun z=>fderiv ℝ F z (e z)
  have df:=reg.differentiableAt (by decide)
  have dj:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have da : DifferentiableAt ℝ a x:=dj.clm_apply de
  have energy : (fun z=>dot (a z) (a z)) =ᶠ[𝓝 x] fun z=>d*dot (e z) (e z):=by
    filter_upwards [reg.eventually (by norm_num),eig] with z rz ez
    exact principal_derivative_pairing F z (e z) (e z) d (rz.differentiableAt (by decide)) ez
  have scalarDiff : DifferentiableAt ℝ (fun z=>dot (e z) (e z)) x:=
    DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp de i).mul (differentiableAt_pi.mp de i)
  have deriv:=DFunLike.congr_fun (energy.fderiv_eq (𝕜:=ℝ)) v
  have left : fderiv ℝ (fun z=>dot (a z) (a z)) x v=2*dot (a x) (fderiv ℝ a x v):=by
    simpa only [sub_zero] using physical_square_direction (G:=a) 0 x v da
  have right : fderiv ℝ (fun z=>dot (e z) (e z)) x v=2*dot (e x) (fderiv ℝ e x v):=by
    simpa only [sub_zero] using physical_square_direction (G:=e) 0 x v de
  rw [left,(scalarDiff.hasFDerivAt.const_mul d).fderiv] at deriv
  change 2*dot (a x) (fderiv ℝ a x v)=d*(fderiv ℝ (fun z=>dot (e z) (e z)) x v) at deriv
  rw [right] at deriv
  have jet : fderiv ℝ a x v=fderiv ℝ F x (fderiv ℝ e x v)+fderiv ℝ (fderiv ℝ F) x v (e x):=
    DFunLike.congr_fun (fderiv_clm_apply dj de) v
  rw [jet] at deriv
  change 2*dotProduct (fderiv ℝ F x (e x)) (_+_)=_ at deriv
  rw [dotProduct_add,show dotProduct (fderiv ℝ F x (e x)) (fderiv ℝ F x (fderiv ℝ e x v))=_ from
    principal_derivative_pairing F x (e x) _ d df eig.self_of_nhds] at deriv
  change dotProduct _ _=0
  linarith

/-- Differentiating the actual inverse-Euler pullback identifies the
derivative of the mismatch, after application of DF, with a Hessian
row. This is a local identity under determinant one. -/
theorem mismatch_direction_push (F : V→V) (q p x w : V) (reg : ContDiffAt ℝ 2 F x)
    (vol : ∀ᶠ z in 𝓝 x,(chartJac F z).det=1) :
    let B:=piolaFlux F (fun z=>z-p)
    let Z:=eulerMismatchField F q p
    fderiv ℝ F x (fderiv ℝ Z x w)=fderiv ℝ (fderiv ℝ F) x (B x) w := by
  intro B Z
  have db:=(piola_euler_regular F p x reg).differentiableAt le_rfl
  have relates : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (B z)=F z-p:=by
    filter_upwards [reg.eventually (by norm_num),vol] with z rz det
    rw [←mat_action,←chartJac_eq (rz.differentiableAt (by decide))]
    change (chartJac F z).mulVec ((chartJac F z).adjugate.mulVec (F z-p))=_
    rw [mulVec_mulVec,mul_adjugate,det,one_smul,one_mulVec]
  have eq:=derivative_of_related_field F B (fun z=>z-p) x reg db (differentiableAt_id.sub_const p) relates w
  have idr (y : V) : HasFDerivAt (fun z : V=>z-p) (ContinuousLinearMap.id ℝ V) y:=(hasFDerivAt_id y).sub_const p
  rw [(idr _).fderiv,ContinuousLinearMap.id_apply,reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) w (B x)] at eq
  have dr : HasFDerivAt (fun z : V=>z-q) (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id x).sub_const q
  change fderiv ℝ F x (fderiv ℝ (fun z=>(z-q)-B z) x w)=_
  rw [(dr.sub db.hasFDerivAt).fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,map_sub,eq];abel

/-- The Euler mismatch has vanishing principal diagonal of its Cartesian
derivative under a constant nonzero squared stretch. -/
theorem principal_mismatch_diagonal (F e : V→V) (q p x : V) (d : ℝ) (nd : d≠0)
    (reg : ContDiffAt ℝ 2 F x) (vol : ∀ᶠ z in 𝓝 x,(chartJac F z).det=1)
    (de : DifferentiableAt ℝ e x) (eig : ∀ᶠ z in 𝓝 x,(pullMetric F z).mulVec (e z)=d • e z) :
    let Z:=eulerMismatchField F q p
    dot (e x) (fderiv ℝ Z x (e x))=0 := by
  intro Z
  have read:=principal_derivative_pairing F x (e x) (fderiv ℝ Z x (e x)) d (reg.differentiableAt (by decide)) eig.self_of_nhds
  rw [mismatch_direction_push F q p x (e x) reg vol,principal_hessian_pairing_zero F e x _ d reg de eig] at read
  exact (mul_eq_zero.mp read.symm).resolve_left nd

/-- The individual principal projector force satisfies the local conservation
identity of §I.4.3. For a unit principal field P is the orthogonal projector.
No pressure potential, pressure rank, global sphere or work sign is used. -/
theorem principal_projector_conservation (F e : V→V) (q p x : V) (d : ℝ) (nd : d≠0)
    (reg : ContDiffAt ℝ 2 F x) (vol : ∀ᶠ z in 𝓝 x,(chartJac F z).det=1)
    (de : DifferentiableAt ℝ e x) (eig : ∀ᶠ z in 𝓝 x,(pullMetric F z).mulVec (e z)=d • e z) :
    let Z:=eulerMismatchField F q p;let P:=fun z=>vecMulVec (e z) (e z)
    dot (divergence P x) (Z x)=vectorDiv (fun z=>(P z).mulVec (Z z)) x := by
  intro Z P
  have eq:=direction_projector_flux e Z x de ((euler_mismatch_regular F q p x reg).differentiableAt le_rfl)
  have diag : dot (e x) (fderiv ℝ Z x (e x))=0:=principal_mismatch_diagonal F e q p x d nd reg vol de eig
  simpa only [diag,add_zero] using eq.symm

end
end Ericksen.Plane.Dilation
