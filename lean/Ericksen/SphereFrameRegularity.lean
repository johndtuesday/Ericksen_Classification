import Ericksen.IntrinsicSphereFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private theorem smooth_dot {A B : V → V} {x : V} (a : ContDiffAt ℝ 2 A x) (b : ContDiffAt ℝ 2 B x) :
    ContDiffAt ℝ 2 (fun y=>dot (A y) (B y)) x :=
  ContDiffAt.sum fun i _=>(contDiffAt_pi.mp a i).mul (contDiffAt_pi.mp b i)

private theorem smooth_length {A : V → V} {x : V} (a : ContDiffAt ℝ 2 A x)
    (pos : 0<Real.sqrt (dot (A x) (A x))) :
    ContDiffAt ℝ 2 (fun y=>Real.sqrt (dot (A y) (A y))) x :=
  (smooth_dot a a).sqrt (Real.sqrt_pos.mp pos).ne'

private theorem smooth_unit {A : V → V} {x : V} (a : ContDiffAt ℝ 2 A x)
    (pos : 0<Real.sqrt (dot (A x) (A x))) : ContDiffAt ℝ 2 (fun y=>unitDirection (A y)) x :=
  ((smooth_length a pos).inv pos.ne').smul a

/-- The radius and radial unit direction have two Cartesian derivatives away from the center. -/
theorem cone_radial_regular (p x : V) (hr : 0<coneRadius p x) :
    ContDiffAt ℝ 2 (coneRadius p) x ∧ ContDiffAt ℝ 2 (coneUnit p) x := by
  have h : ContDiffAt ℝ 2 (fun z : V=>z-p) x:=contDiffAt_id.sub contDiffAt_const
  exact ⟨smooth_length h hr,smooth_unit h hr⟩

/-- The radial Gram reading, angular gradient, positive speed and all three
oriented frame rows inherit two Cartesian derivatives from the metric entries. -/
theorem cone_frame_regular (T : V → Mat) (p x : V) (hr : 0<coneRadius p x)
    (hv : 0<coneSpeed T p x) (reg : ∀ i j, ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    ContDiffAt ℝ 2 (coneReading T p) x ∧ ContDiffAt ℝ 2 (coneGradient T p) x ∧
      ContDiffAt ℝ 2 (coneSpeed T p) x ∧ ∀ i,ContDiffAt ℝ 2 (fun y=>coneFrame T p y i) x := by
  obtain ⟨_,de⟩:=cone_radial_regular p x hr
  have h : ContDiffAt ℝ 2 (fun y=>(T y).mulVec (coneUnit p y)) x := by
    apply contDiffAt_pi.mpr; intro i
    change ContDiffAt ℝ 2 (fun z=>∑ j,T z i j*coneUnit p z j) x
    exact ContDiffAt.sum fun j _=>(reg i j).mul (contDiffAt_pi.mp de j)
  have du:=smooth_dot de h
  have dw : ContDiffAt ℝ 2 (coneGradient T p) x :=
    (contDiffAt_const (c:=(2:ℝ))).smul (h.sub (du.smul de))
  have dn:=smooth_unit dw hv
  refine ⟨du,dw,smooth_length dw hv,?_⟩
  intro i;fin_cases i
  · exact de
  · exact dn
  · apply contDiffAt_pi.mpr
    intro j;fin_cases j <;> apply ContDiffAt.sub <;> apply ContDiffAt.mul
    all_goals first | exact contDiffAt_pi.mp de _ | exact contDiffAt_pi.mp dn _

/-- A third Cartesian derivative of the placed deformation supplies two
derivatives of every component of its pullback metric. -/
theorem cone_pull_metric_regular {F : V → V} {x : V} (h : ContDiffAt ℝ 3 F x) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun y=>pullMetric F y i j) x := by
  have ent (a b : Fin 3) : ContDiffAt ℝ 2 (fun y=>chartJac F y a b) x :=
    ((contDiffAt_pi.mp h a).fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  change ContDiffAt ℝ 2 (fun z=>∑ k,chartJac F z k i*chartJac F z k j) x
  exact ContDiffAt.sum fun k _=>(ent k i).mul (ent k j)

end
end Ericksen.Plane.Dilation
