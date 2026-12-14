import Ericksen.PureDilationRotationExclusion
import Ericksen.EulerMetricCurrent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Subtracting the normalized Euler field from a proper generator leaves
the original angular and translation velocities as a Killing field. -/
theorem unit_generator_split (Y : Generator 1) (x : V) :
    Y.field x=x+(KillingData.generator (Y.spin,Y.translation)).field x := by
  rw [KillingData.generator_field,Generator.field,Y.rotation_eq_cross];simp [KillingData.field,add_assoc]

/-- Divergence of a symmetric strain applied to a unit-rate proper generator.
Skew velocity contributes no trace, even with a nonzero translation. -/
theorem similarity_strain_divergence (B : V → Mat) (Y : Generator 1) (x : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>B z i j) x)
    (sym : ∀ᶠ z in 𝓝 x,∀ i j,B z i j=B z j i) :
    vectorDiv (fun z=>(B z).mulVec (Y.field z)) x=dot (divergence B x) (Y.field x)+(B x).trace := by
  let s:=KillingData.generator (Y.spin,Y.translation)
  let E:=fun z : V=>(B z).mulVec z
  let K:=killingFlux B s
  have de (i : Fin 3) : DifferentiableAt ℝ (fun z=>E z i) x:=by
    change DifferentiableAt ℝ (fun z=>∑ j,B z i j*z j) x
    exact DifferentiableAt.sum fun j _=>(reg i j).mul (differentiableAt_apply j x)
  have ds:=(similarity_field_derivative s x).differentiableAt
  have dk (i : Fin 3) : DifferentiableAt ℝ (fun z=>K z i) x:=by
    change DifferentiableAt ℝ (fun z=>∑ j,B z i j*s.field z j) x
    exact DifferentiableAt.sum fun j _=>(reg i j).mul (differentiableAt_pi.mp ds j)
  have split : (fun z=>(B z).mulVec (Y.field z))=fun z=>E z+K z:=by
    funext z;rw [unit_generator_split,mulVec_add];rfl
  have div : vectorDiv (fun z=>E z+K z) x=vectorDiv E x+vectorDiv K x:=by
    simp only [vectorDiv,Pi.add_apply,partialD,fderiv_add (de _) (dk _),ContinuousLinearMap.add_apply,Finset.sum_add_distrib]
  rw [split,div,euler_metric_current_divergence B x reg sym,killing_flux_div B s reg sym,unit_generator_split]
  change dotProduct _ _+_+dotProduct _ _=dotProduct _ (_+_)+_
  rw [dotProduct_add];ring

/-- The derivative of the centered squared norm has components 2 B Y
whenever the map takes Y to the centered Euler velocity at the point. -/
theorem mixed_radius_gradient {G : V → V} (p x : V) (Y : Generator 1)
    (df : DifferentiableAt ℝ G x) (law : fderiv ℝ G x (Y.field x)=G x-p) (i : Fin 3) :
    partialD i (fun z=>dot (G z-p) (G z-p)) x=2*(pullMetric G x).mulVec (Y.field x) i := by
  have derivative := (df.hasFDerivAt.sub_const p).fderiv
  have h:=placed_norm_partial (fun z=>G z-p) (df.sub_const p) i
  rw [derivative] at h
  rw [h,←law,pullMetric,chartJac_eq df,←mulVec_mulVec,mat_action]
  congr 1
  change dotProduct _ _=∑ j,jac G x j i*fderiv ℝ G x (Y.field x) j
  apply Finset.sum_congr rfl;intro j _
  exact mul_comm _ _

/-- The physical Cartesian mixed-radius Poisson identity holds on every
Euler-related germ, before assuming constancy of the pressure contraction. -/
theorem mixed_radius_laplacian {G : V → V} (p x : V) (Y : Generator 1)
    (reg : ContDiffAt ℝ 2 G x) (law : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p) :
    shearLaplacian (fun y=>dot (G y-p) (G y-p)) x=
      2*(dot (divergence (pullMetric G) x) (Y.field x)+(pullMetric G x).trace) := by
  let B:=pullMetric G
  let H:=fun y=>(B y).mulVec (Y.field y)
  have ent:=pullMetric_diff G reg
  have diff (i : Fin 3) : DifferentiableAt ℝ (fun y=>H y i) x:=by
    change DifferentiableAt ℝ (fun y=>∑ j,B y i j*Y.field y j) x
    exact DifferentiableAt.sum fun j _=> (ent i j).mul (differentiableAt_pi.mp (similarity_field_derivative Y x).differentiableAt j)
  have row (i : Fin 3) : partialD i (partialD i (fun y=>dot (G y-p) (G y-p))) x=2*partialD i (fun y=>H y i) x:=by
    have germ : partialD i (fun y=>dot (G y-p) (G y-p)) =ᶠ[𝓝 x] fun y=>2*H y i:=
      (law.and (reg.eventually (by norm_num))).mono fun y h=>mixed_radius_gradient p y Y (h.2.differentiableAt (by decide)) h.1 i
    simp only [partialD,germ.fderiv_eq,fderiv_const_mul (diff i),ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [←similarity_strain_divergence B Y x ent (Eventually.of_forall (pullMetric_symmetric G))]
  simp only [shearLaplacian,row,vectorDiv,Finset.mul_sum,H]

end
end Ericksen.Plane.Dilation
