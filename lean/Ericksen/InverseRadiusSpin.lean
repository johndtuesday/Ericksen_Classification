import Ericksen.SourceAngularPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The log of the physical centered Euclidean radius. -/
def centeredLogRadius (q x : V) := Real.log (coneRadius q x)

/-- Differential of log radius away from the center, evaluated on the
actual Cartesian test vector with the Euclidean (rather than sup) norm. -/
theorem centered_log_radius_jet (q x : V) (away : x≠q) :
    DifferentiableAt ℝ (centeredLogRadius q) x ∧ ∀ v : V,
      fderiv ℝ (centeredLogRadius q) x v=dot (x-q) v/dot (x-q) (x-q) := by
  let N:=fun y : V=>dot (y-q) (y-q)
  have dn : DifferentiableAt ℝ N x:=by
    change DifferentiableAt ℝ (fun y : V=>∑ i,(y i-q i)*(y i-q i)) x
    exact DifferentiableAt.sum fun i _=>((differentiableAt_apply i x).sub_const _).mul ((differentiableAt_apply i x).sub_const _)
  have pos : 0<N x:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun e=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp e.symm)))
  have eq : centeredLogRadius q=fun y=>Real.log (N y)/2:=by
    funext y;exact Real.log_sqrt (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
  rw [eq];simp only [div_eq_mul_inv (Real.log _)]
  have hd:=(dn.log pos.ne').hasFDerivAt.mul_const (2:ℝ)⁻¹
  refine ⟨hd.differentiableAt,fun v=>?_⟩
  have ed : HasFDerivAt (fun y : V=>y-q) (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id _).sub_const q
  have der:=Tilt.dot_derivative (fun _=>v) _ _ ed.differentiableAt ed.differentiableAt
  change fderiv ℝ N x v=dot (fderiv ℝ (fun y=>y-q) x v) (x-q)+dot (x-q) (fderiv ℝ (fun y=>y-q) x v) at der
  rw [ed.fderiv,ContinuousLinearMap.id_apply,show dot v (x-q)=dot (x-q) v from dotProduct_comm ..] at der
  have d:=((Real.hasDerivAt_log pos.ne').comp_hasFDerivAt x dn.hasFDerivAt).mul_const (2:ℝ)⁻¹
  change fderiv ℝ (fun y=>(Real.log ∘ N) y*2⁻¹) x v=_
  rw [d.fderiv];change (2:ℝ)⁻¹*((N x)⁻¹*fderiv ℝ N x v)=_
  rw [der];dsimp only [N];ring

/-- The radial component of a physical field at any noncentral mark, in
log radius. It agrees with the unnormalized unit-section reading at radius one. -/
def logRadialComponent (Z : V→V) (q x : V) := dot (x-q) (Z x)/dot (x-q) (x-q)

/-- The unit spherical reading of Z is its actual log-radius component. -/
theorem radial_component_at_unit (Z : V→V) (q : V) (U : Mat) (ort : U.transpose*U=1) (z : ℝ×ℝ) :
    logRadialComponent Z q (regularShellMark q U z)=unitRadialComponent Z q U z := by
  have unit:=sphere_row_dot (polar_directions_orthogonal U ort z.1 z.2) 0 0
  have n : regularShellMark q U z-q=U.mulVec (polarDirections z.1 z.2 0):=by simp [regularShellMark,shellPoint]
  change _/dotProduct _ _=_
  rw [n]
  have e : dotProduct (U.mulVec (polarDirections z.1 z.2 0)) (U.mulVec (polarDirections z.1 z.2 0))=1:=by simpa using unit
  rw [e,div_one];simp [unitRadialComponent,n]

/-- At corresponding physical points, differentiating a local inverse's
source log radius along the target spin gives the positive radial component
of Z. This sign follows from matching, inverse differentiation and unit determinant. -/
theorem inverse_radius_spin_reading (F G : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (away : x≠q) (df : DifferentiableAt ℝ F x)
    (dg : DifferentiableAt ℝ G (F x)) (inv : G ∘ F =ᶠ[𝓝 x] id) (vol : (chartJac F x).det=1)
    (law : fderiv ℝ F x (Y.field x)=D.field (F x)) :
    fderiv ℝ (centeredLogRadius q ∘ G) (F x) (D.rotation (F x-p))=logRadialComponent (eulerMismatchField F q p) q x := by
  let J:=fderiv ℝ F x;let K:=fderiv ℝ G (F x)
  have base : G (F x)=x:=inv.self_of_nhds
  have back (v : V) : K (J v)=v:=by
    have a:=inv.fderiv_eq (𝕜:=ℝ);rw [fderiv_comp x dg df,fderiv_id] at a
    exact DFunLike.congr_fun a v
  have move : K (D.field (F x))=Y.field x:=law ▸ back (Y.field x)
  let Z:=eulerMismatchField F q p
  have z : Z x=(x-q)-K (F x-p):=by
    have hit:=congrArg K (euler_mismatch_push F q p x df vol)
    rw [map_sub,back,back] at hit;exact hit
  rw [proper_centered_velocity D p _ cd,map_add,proper_centered_velocity Y q _ cy] at move
  have vec : K (D.rotation (F x-p))=Z x+Y.rotation (x-q):=by rw [z];abel_nf at move ⊢;linear_combination (norm:=abel) move
  obtain ⟨rd,read⟩:=centered_log_radius_jet q x away
  rw [show fderiv ℝ (centeredLogRadius q ∘ G) (F x)=_ from fderiv_comp _ (base.symm ▸ rd) dg,ContinuousLinearMap.comp_apply,base]
  change fderiv ℝ (centeredLogRadius q) x (K _)=_
  rw [vec,read];change dotProduct _ (_+_)/_=_
  have sk:=Y.skew (x-q) (x-q)
  change dotProduct _ _+dotProduct _ _=0 at sk
  rw [dotProduct_comm (Y.rotation (x-q))] at sk
  rw [dotProduct_add,show dotProduct (x-q) (Y.rotation (x-q))=0 by linarith,add_zero];rfl

/-- In an oriented unit target axis ruler, omega times the longitude derivative
of the inverse log radius is precisely the source log-radius component of Z. -/
theorem inverse_angular_radius_reading (F G : V→V) (Y D : Generator 1) (q p : V) (T : Mat) (ω : ℝ) (t : ℝ×ℝ) (x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : T.transpose*T=1) (det : T.det=1)
    (spin : D.spin=ω • T.mulVec (basisVector 2)) (mark : F x=regularShellMark p T t)
    (away : x≠q) (df : DifferentiableAt ℝ F x) (dg : DifferentiableAt ℝ G (F x))
    (inv : G ∘ F =ᶠ[𝓝 x] id) (vol : (chartJac F x).det=1) (law : fderiv ℝ F x (Y.field x)=D.field (F x)) :
    ω*deriv (fun b=>centeredLogRadius q (G (regularShellMark p T (t.1,b)))) t.2=logRadialComponent (eulerMismatchField F q p) q x := by
  let h:=centeredLogRadius q ∘ G
  have val : G (F x)=x:=inv.self_of_nhds
  have d : DifferentiableAt ℝ h (F x):=((val.symm ▸ (centered_log_radius_jet q x away).1) : DifferentiableAt ℝ (centeredLogRadius q) (G (F x))).comp _ dg
  have rot:=shell_rotation_read D T 1 ω ort det spin (polarDirections t.1 t.2 0)
  rw [(polar_spin_actions t.1 t.2).1] at rot;simp only [one_smul,map_smul,Cartesian.linear_apply] at rot
  have n : F x-p=T.mulVec (polarDirections t.1 t.2 0):=by simp [mark,regularShellMark,shellPoint]
  have path:=(shell_flux_coordinate_jets p T t.1 t.2).2.1
  rw [mark] at d
  have out:=d.hasFDerivAt.comp_hasDerivAt t.2 path
  have a:=inverse_radius_spin_reading F G Y D q p x cy cd away df dg inv vol law
  change fderiv ℝ h (F x) (D.rotation (F x-p))=_ at a
  rw [n,rot,map_smul,smul_eq_mul,mark] at a
  exact (congrArg (fun v=>ω*v) out.deriv).trans a

end
end Ericksen.Plane.Dilation
