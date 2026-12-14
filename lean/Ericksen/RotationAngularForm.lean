import Ericksen.MeridianOrbitEnergy

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The cancellation behind closedness of the angular form. Its only
geometric hypothesis is perpendicularity of the spin and the velocity. -/
theorem angular_cross_identity (s Y a b : V) (perp : dot s Y=0) :
    dot Y Y*dot (crossProduct s a) b =
      dot Y b*dot Y (crossProduct s a)-dot Y a*dot Y (crossProduct s b) := by
  simp [dot,crossProduct,Fin.sum_univ_three] at perp ⊢
  linear_combination (Y 0*(a 1*b 2-a 2*b 1)+Y 1*(a 2*b 0-a 0*b 2)+Y 2*(a 0*b 1-a 1*b 0))*perp

/-- Pullback of the normalized target angular one-form to an arbitrary smooth
parameter domain, evaluated on a tangent vector at that parameter. -/
def rotationForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Generator 0)
    (F : E → V) (w : E → E) (q : E) :=
  dot (t.field (F q)) (fderiv ℝ F q (w q))/speedSq t (F q)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dot_rate (A B : E → V) (x v : E) (a : DifferentiableAt ℝ A x) (b : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y => dot (A y) (B y)) x v=dot (fderiv ℝ A x v) (B x)+dot (A x) (fderiv ℝ B x v) := by
  let en (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have row (i : Fin 3) := ((en i).hasFDerivAt.comp x a.hasFDerivAt).mul ((en i).hasFDerivAt.comp x b.hasFDerivAt)
  have h := (HasFDerivAt.sum (u:=Finset.univ) (fun i _ => row i)).fderiv
  rw [show fderiv ℝ (fun y => dot (A y) (B y)) x=_ from h]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,dot,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; dsimp [en]; ring

/-- Quotient rule evaluated in a specified direction in a normed parameter space. -/
theorem ratio_differential (a b : E → ℝ) (x v : E) (da : DifferentiableAt ℝ a x)
    (db : DifferentiableAt ℝ b x) (nz : b x≠0) :
    fderiv ℝ (fun z => a z/b z) x v=(fderiv ℝ a x v*b x-a x*fderiv ℝ b x v)/(b x)^2 := by
  have inv := (hasDerivAt_inv nz).comp_hasFDerivAt x db.hasFDerivAt
  have eq := (da.hasFDerivAt.mul inv).fderiv
  simp only [div_eq_mul_inv]
  change fderiv ℝ (fun z => a z*(((fun t : ℝ => t⁻¹) ∘ b) z)) x v=_
  rw [eq]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_apply]
  field_simp [nz]; ring

/-- Derivative of the pulled-back angular form along an arbitrary source field;
the last term includes the derivative of the vector on which the form acts. -/
theorem rotation_form_derivative (t : Generator 0) (F : E → V) (w : E → E) (x v : E)
    (reg : ContDiffAt ℝ 2 F x) (dw : DifferentiableAt ℝ w x) (away : speedSq t (F x)≠0) :
    let Y := t.field (F x)
    let L := fderiv ℝ F x
    let n := speedSq t (F x)
    fderiv ℝ (rotationForm t F w) x v =
      ((dot (t.rotation (L v)) (L (w x))+dot Y (L (fderiv ℝ w x v)+fderiv ℝ (fderiv ℝ F) x v (w x)))*n-
      dot Y (L (w x))*(2*dot Y (t.rotation (L v))))/n^2 := by
  intro Y L n
  have df := reg.differentiableAt (by decide)
  have dg := (reg.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  let A := t.field ∘ F
  let B := fun z => fderiv ℝ F z (w z)
  have field : HasFDerivAt t.field t.rotation (F x) := by simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
  have da : HasFDerivAt A (t.rotation.comp L) x := field.comp x df.hasFDerivAt
  have db := dg.hasFDerivAt.clm_apply dw.hasFDerivAt
  have num : DifferentiableAt ℝ (fun z => dot (A z) (B z)) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun i _ => (differentiableAt_pi.mp da.differentiableAt i).mul (differentiableAt_pi.mp db.differentiableAt i)
  have den : DifferentiableAt ℝ (fun z => dot (A z) (A z)) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun i _ => (differentiableAt_pi.mp da.differentiableAt i).mul (differentiableAt_pi.mp da.differentiableAt i)
  change fderiv ℝ (fun z => dot (A z) (B z)/dot (A z) (A z)) x v=_
  rw [ratio_differential _ _ _ _ num den away]
  rw [dot_rate A B x v da.differentiableAt db.differentiableAt,dot_rate A A x v da.differentiableAt da.differentiableAt,
    da.fderiv,show fderiv ℝ B x=_ from db.fderiv]
  change ((dot (t.rotation (L v)) (L (w x))+dot Y (L (fderiv ℝ w x v)+fderiv ℝ (fderiv ℝ F) x v (w x)))*n-
    dot Y (L (w x))*(dot (t.rotation (L v)) Y+dot Y (t.rotation (L v))))/n^2=_
  rw [show dot (t.rotation (L v)) Y=dot Y (t.rotation (L v)) from dotProduct_comm ..]
  dsimp [n,Y,A,B,L,speedSq]; ring

/-- The angular one-form of a pure target rotation is closed on every
off-axis C² pullback, including noncommuting radial and axial source fields. -/
theorem pulled_rotation_closed (t : Generator 0) (pure : dot t.spin t.translation=0)
    (F : E → V) (v w : E → E) (x : E) (reg : ContDiffAt ℝ 2 F x)
    (dv : DifferentiableAt ℝ v x) (dw : DifferentiableAt ℝ w x) (away : speedSq t (F x)≠0) :
    fderiv ℝ (rotationForm t F w) x (v x)-fderiv ℝ (rotationForm t F v) x (w x)=
      dot (t.field (F x)) (fderiv ℝ F x (fderiv ℝ w x (v x)-fderiv ℝ v x (w x)))/speedSq t (F x) := by
  let Y := t.field (F x); let L := fderiv ℝ F x
  have perp : dot t.spin Y=0 := by
    change dotProduct t.spin Y=0; simp [Y,Generator.field,t.rotation_eq_cross,show dotProduct t.spin t.translation=0 from pure]
  have cross := angular_cross_identity t.spin Y (L (v x)) (L (w x)) perp
  simp only [←t.rotation_eq_cross] at cross
  have sym := reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) (v x) (w x)
  have sk := t.skew (L (v x)) (L (w x))
  rw [show dot (L (v x)) (t.rotation (L (w x)))=dot (t.rotation (L (w x))) (L (v x)) from dotProduct_comm ..] at sk
  rw [rotation_form_derivative t F w x (v x) reg dw away,rotation_form_derivative t F v x (w x) reg dv away,
    sym,map_sub]
  simp only [show ∀ a b, dot (t.field (F x)) (a+b)=dot (t.field (F x)) a+dot (t.field (F x)) b from fun a b => dotProduct_add ..,
    show ∀ a b, dot (t.field (F x)) (a-b)=dot (t.field (F x)) a-dot (t.field (F x)) b from fun a b => dotProduct_sub ..]
  field_simp [away]
  dsimp only [Y,L] at cross sk
  unfold speedSq
  linear_combination 2*dot (t.field (F x)) (t.field (F x))*cross-(dot (t.field (F x)) (t.field (F x)))^2*sk

end
end Ericksen.Plane.CylinderModes
