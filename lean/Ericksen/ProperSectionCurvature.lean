import Ericksen.ProperTimeDifferential

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Normalized Cartesian velocity on a developed two-dimensional section. -/
def properSectionVelocity (Y : Generator 1) (u : V) (ε : ℝ) (X : P → V) (z : P) :=
  u+ε • properIncrement Y (X z)

/-- Connection covector on the label section obtained from the actual velocity
and the two tangent vectors. A common conformal multiplier cancels. -/
def properConnection (Y : Generator 1) (u : V) (ε : ℝ) (X : P → V) (z : P) : P :=
  let V₀:=properSectionVelocity Y u ε X z
  fun i=>dot V₀ (dir (basisVector i) X z)/dot V₀ V₀

/-- Curvature coefficient expressed only in velocity, the two tangent vectors,
and the fixed proper increment. It has no reciprocal power of the zoom. -/
def properCurvatureCoeff (Y : Generator 1) (v a b : V) :=
  let A:=properIncrement Y
  let U:=dot v v
  (dot (A b) a-dot (A a) b)/U -
    (dot v a*(2*dot v (A b))-dot v b*(2*dot v (A a)))/U^2

private lemma dot_diff {f g : P → V} {x : P} (h : DifferentiableAt ℝ f x) (l : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => dot (f y) (g y)) x :=
  DifferentiableAt.sum (fun i _ => (differentiableAt_pi.mp h i).mul (differentiableAt_pi.mp l i))

private lemma derivative_dot {f g : P → V} {x : P} (h : DifferentiableAt ℝ f x) (l : DifferentiableAt ℝ g x) (u : P) :
    dir u (fun y => dot (f y) (g y)) x = dot (dir u f x) (g x)+dot (f x) (dir u g x) := by
  have d (a) := (differentiableAt_pi.mp h a).mul (differentiableAt_pi.mp l a)
  unfold dir dot
  rw [fderiv_sum (fun i _ => d i)]
  simp only [ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [fderiv_mul (differentiableAt_pi.mp h i) (differentiableAt_pi.mp l i),
    (hasFDerivAt_pi'.mp h.hasFDerivAt i).fderiv,(hasFDerivAt_pi'.mp l.hasFDerivAt i).fderiv]
  simp; ring

/-- On any twice differentiable physical section, the connection curl equals
the scale times the displayed algebraic coefficient, exactly at finite zoom. -/
theorem proper_connection_curvature (Y : Generator 1) (u : V) (ε : ℝ) (X : P → V) {x : P}
    (reg : ContDiffAt ℝ 2 X x) (nz : properSectionVelocity Y u ε X x≠0) :
    curl (phaseJac (properConnection Y u ε X) x)=ε*properCurvatureCoeff Y
      (properSectionVelocity Y u ε X x) (dir (basisVector 0) X x) (dir (basisVector 1) X x) := by
  let T:=fun i : Fin 2=>dir (basisVector i) X
  let W:=properSectionVelocity Y u ε X
  let speed:=fun z=>dot (W z) (W z)
  let mixed:=fun i z=>dot (W z) (T i z)
  let Ω:=properIncrement Y
  have speed_ne : speed x≠0:=fun e=>nz (dotProduct_self_eq_zero.mp e)
  have dx := reg.differentiableAt (by norm_num)
  have td (i) : DifferentiableAt ℝ (T i) x :=
    ((reg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have yd : HasFDerivAt W (ε • Ω.comp (fderiv ℝ X x)) x :=
    ((Ω.hasFDerivAt.comp x dx.hasFDerivAt).const_smul ε).const_add u
  have dy (i : Fin 2) : dir (basisVector i) W x=ε • Ω (T i x) :=
    DFunLike.congr_fun yd.fderiv _
  have dU : DifferentiableAt ℝ speed x := dot_diff yd.differentiableAt yd.differentiableAt
  have dm (i) : DifferentiableAt ℝ (mixed i) x := dot_diff yd.differentiableAt (td i)
  have scaleL (a b : V) : dot (ε • a) b=ε*dot a b := by
    simp [dot,Finset.mul_sum,mul_assoc]
  have scaleR (a b : V) : dot a (ε • b)=ε*dot a b := by
    simp [dot,Finset.mul_sum,mul_left_comm]
  have ds (i) : partial₂ i speed x=ε*(2*dot (W x) (Ω (T i x))) := by
    have eq' := derivative_dot yd.differentiableAt yd.differentiableAt (basisVector i)
    rw [dy,scaleL,scaleR] at eq'
    have comm (a b : V) : dot a b=dot b a := by simp [dot,mul_comm]
    rw [comm (Ω _) (W x)] at eq'; change dir _ (fun y => dot (W y) (W y)) x=_; rw [eq']; ring
  have dm' (k i) : partial₂ k (mixed i) x =
      ε*dot (Ω (T k x)) (T i x)+dot (W x) (dir (basisVector k) (T i) x) := by
    have a := derivative_dot yd.differentiableAt (td i) (basisVector k)
    rw [dy,scaleL] at a; exact a
  have partialA (k i) : partial₂ k (fun y => (properConnection Y u ε X) y i) x =
      partial₂ k (mixed i) x/speed x - mixed i x*partial₂ k speed x/speed x^2 := by
    have ir := (hasDerivAt_inv speed_ne).hasFDerivAt.comp x dU.hasFDerivAt
    unfold partial₂ properConnection
    simp only [div_eq_mul_inv]
    change (fderiv ℝ (fun y => mixed i y*(Inv.inv ∘ speed) y) x) (basisVector k)=_
    rw [fderiv_mul (dm i) ir.differentiableAt,ir.fderiv]
    simp [pow_two]; ring
  have dT (k i : Fin 2) : dir (basisVector k) (T i) x =
      fderiv ℝ (fderiv ℝ X) x (basisVector k) (basisVector i) := by
    change (fderiv ℝ (fun y => fderiv ℝ X y (basisVector i)) x) (basisVector k) = _
    rw [fderiv_clm_apply ((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl) (differentiableAt_const _)]
    simp
  have mixedEq : dir (basisVector 1) (T 0) x=dir (basisVector 0) (T 1) x := by
    rw [dT,dT]; exact reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  change partial₂ 1 (fun y => (properConnection Y u ε X) y 0) x - partial₂ 0 (fun y => (properConnection Y u ε X) y 1) x=_
  rw [partialA,partialA,dm',dm',ds,ds,mixedEq]
  dsimp [properCurvatureCoeff,T,W,Ω,speed,mixed]; ring


/-- For a physically matched pair on two sections, the phase one-form is the
target connection minus the source connection. Its curl has the explicit
factor ε whenever both sections are regular and both velocities move.
The identity itself allows arbitrary paired sections. -/
theorem proper_phase_curl (Y D : Generator 1) (u v : V) (ε : ℝ) (X Z : P → V) (x : P)
    (rx : ContDiffAt ℝ 2 X x) (rz : ContDiffAt ℝ 2 Z x)
    (nx : properSectionVelocity Y u ε X x≠0) (nz : properSectionVelocity D v ε Z x≠0) :
    let c:=properConnection D v ε Z
    let g:=properConnection Y u ε X
    curl (phaseJac (fun z=>c z-g z) x) = ε*(
      properCurvatureCoeff D (properSectionVelocity D v ε Z x) (dir (basisVector 0) Z x) (dir (basisVector 1) Z x)-
      properCurvatureCoeff Y (properSectionVelocity Y u ε X x) (dir (basisVector 0) X x) (dir (basisVector 1) X x)) := by
  have reg (A : Generator 1) (y : V) (f : P → V) (r : ContDiffAt ℝ 2 f x)
      (ny : properSectionVelocity A y ε f x≠0) (i : Fin 2) :
      DifferentiableAt ℝ (fun z=>properConnection A y ε f z i) x:=by
    have dv : DifferentiableAt ℝ (properSectionVelocity A y ε f) x:=
      (((properIncrement A).differentiableAt.comp x (r.differentiableAt (by decide))).const_smul ε).const_add _
    have dt : DifferentiableAt ℝ (dir (basisVector i) f) x:=
      ((r.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    change DifferentiableAt ℝ (fun z=>dot (properSectionVelocity A y ε f z) (dir (basisVector i) f z)/dot (properSectionVelocity A y ε f z) (properSectionVelocity A y ε f z)) x
    exact (dot_diff dv dt).mul (((hasDerivAt_inv (fun e=>ny (dotProduct_self_eq_zero.mp e))).hasFDerivAt.comp x (dot_diff dv dv).hasFDerivAt).differentiableAt)
  have eq (i j : Fin 2) : partial₂ i (fun z=>properConnection D v ε Z z j-properConnection Y u ε X z j) x=
      partial₂ i (fun z=>properConnection D v ε Z z j) x-partial₂ i (fun z=>properConnection Y u ε X z j) x:= by
    simp [partial₂,fderiv_sub (reg D v Z rz nz j) (reg Y u X rx nx j)]
  have h:=proper_connection_curvature Y u ε X rx nx
  have k:=proper_connection_curvature D v ε Z rz nz
  simp only [curl,phaseJac,Pi.sub_apply,eq] at *; linarith

end
end Ericksen.Plane.Dilation
