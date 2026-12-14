import Ericksen.ProperLogTime

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

private theorem pair_diff {f g : V → V} {x : V} (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun z=>dot (f z) (g z)) x :=
  DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp h i).mul (differentiableAt_pi.mp k i)

/-- The spatial differential of the normalized time has the same finite
formula at every scale, including zero. It is measured on any test vector. -/
theorem proper_log_time_differential (ε : ℝ) (p x v : V) (hp : p≠0) (hx : p+ε • x≠0) :
    fderiv ℝ (properLogTime ε p) x v=dot (p+ε • x) v/dot (p+ε • x) (p+ε • x) := by
  let X:=fun z : V=>p+ε • z
  have pp : dot p p≠0:=fun e=>hp (dotProduct_self_eq_zero.mp e)
  have xx : dot (X x) (X x)≠0:=fun e=>hx (dotProduct_self_eq_zero.mp e)
  by_cases e : ε=0
  · subst ε
    have h:=Tilt.dot_derivative (fun _=>v) (fun _=>p) id (x:=x) (differentiableAt_const _) differentiableAt_id
    change fderiv ℝ (fun z : V=>dot p z) x v=_ at h
    simp [Tilt.dir,fderiv_const,dot] at h
    rw [show properLogTime 0 p=(fun z=>dot p z/dot p p) from funext (fun z=>by simp [properLogTime])]
    simp only [properLogTime,if_pos rfl,zero_smul,add_zero,div_eq_mul_inv]
    have md : DifferentiableAt ℝ (fun z : V=>dot p z) x:=pair_diff (f:=fun _=>p) (g:=id) (differentiableAt_const _) differentiableAt_id
    rw [fderiv_mul_const md]
    simp [h,dot,mul_comm]
  have dX : HasFDerivAt X (ε • ContinuousLinearMap.id ℝ V) x:=((hasFDerivAt_id x).const_smul ε).const_add p
  let N:=fun z=>dot (X z) (X z)
  have dN : DifferentiableAt ℝ N x:=pair_diff dX.differentiableAt dX.differentiableAt
  have evalN : fderiv ℝ N x v=2*ε*dot (X x) v:=by
    have h:=Tilt.dot_derivative (fun _=>v) X X dX.differentiableAt dX.differentiableAt
    change fderiv ℝ N x v=dot (fderiv ℝ X x v) (X x)+dot (X x) (fderiv ℝ X x v) at h
    rw [h,dX.fderiv];change dotProduct (ε • v) (X x)+dotProduct (X x) (ε • v)=_
    rw [smul_dotProduct,dotProduct_smul,dotProduct_comm v (X x)];change ε*dot (X x) v+ε*dot (X x) v=2*ε*dot (X x) v;ring
  let R:=fun z=>N z*(dot p p)⁻¹
  have dR:=dN.hasFDerivAt.mul_const (dot p p)⁻¹
  have nr : R x≠0:=mul_ne_zero xx (inv_ne_zero pp)
  have logD:=(Real.hasDerivAt_log nr).hasFDerivAt.comp x dR
  have H:=logD.mul_const (2*ε)⁻¹
  rw [show properLogTime ε p=(fun z=>Real.log (R z)*(2*ε)⁻¹) from funext (fun z=>by simp [properLogTime,e,R,N,X,div_eq_mul_inv])]
  simp only [properLogTime,if_neg e,div_eq_mul_inv]
  change fderiv ℝ (fun z=>Real.log (R z)*(2*ε)⁻¹) x v=dot (X x) v*(N x)⁻¹
  erw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,evalN,R,div_eq_mul_inv]
  field_simp [pp,e,N,xx] <;> ring

/-- Unit flow speed for the actual normalized proper generator. Skewness
kills its rotation in the radial derivative at every regular point. -/
theorem proper_log_time_unit (Y : Generator 1) (ε : ℝ) (p x : V) (hp : p≠0) (hx : p+ε • x≠0) :
    fderiv ℝ (properLogTime ε p) x (properIncrement Y (p+ε • x))=1 := by
  rw [proper_log_time_differential ε p x _ hp hx]
  let z:=p+ε • x
  have sk:=Y.skew z z
  rw [show dot (Y.rotation z) z=dot z (Y.rotation z) from dotProduct_comm ..] at sk
  change (dotProduct z (z+Y.rotation z))/dot z z=1
  rw [dotProduct_add,show dotProduct z (Y.rotation z)=0 by change dot z (Y.rotation z)=0;linarith,add_zero]
  exact div_self (fun e=>hx (dotProduct_self_eq_zero.mp e))

/-- The time vanishes on the based constant-radius section at nonzero
scale, and also at the marked origin at every scale. -/
theorem proper_time_section (ε : ℝ) (p : V) (hp : p≠0) :
    properLogTime ε p 0=0 ∧ ∀ x,ε≠0 →
    dot (p+ε • x) (p+ε • x)=dot p p → properLogTime ε p x=0 := by
  have pp : dot p p≠0:=fun e=>hp (dotProduct_self_eq_zero.mp e)
  constructor
  · by_cases h : ε=0 <;> simp [properLogTime,h,pp,show dot p (0:V)=0 from dotProduct_zero p]
  · intro x h e;simp [properLogTime,h,e,pp]

end
end Ericksen.Plane.Dilation
