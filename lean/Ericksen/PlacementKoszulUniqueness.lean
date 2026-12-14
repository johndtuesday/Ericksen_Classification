import Ericksen.PlacementCovariantDerivative

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

open Ericksen.Local.Cartesian

/-- The homogeneous part of a Cartesian connection is a continuous
bilinear map on the two tangent inputs at each particle. -/
theorem placement_correction_bilinear (X : V→V) (z : V) :
    ∃ A : V→L[ℝ](V→L[ℝ]V),∀ u v,A u v=placementCorrection X z u v := by
  let J : V→L[ℝ]V := (jac X z)⁻¹.mulVecLin.toContinuousLinearMap
  let post : (V→L[ℝ]V)→L[ℝ](V→L[ℝ]V) := (ContinuousLinearMap.compL ℝ V V V) J
  exact ⟨post.comp (fderiv ℝ (fderiv ℝ X) z),fun _ _=>rfl⟩

/-- The connection differentiates a scalar multiple by the product rule
on arbitrary differentiable material fields. -/
theorem placement_covariant_leibniz {X W : V→V} {a : V→ℝ} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (live : (jac X z).det≠0) (da : DifferentiableAt ℝ a z) (dw : DifferentiableAt ℝ W z) (u : V) :
    placementCovariant X (fun y=>a y • W y) z u=fderiv ℝ a z u • W z+a z • placementCovariant X W z u := by
  obtain ⟨A,eq⟩:=placement_correction_bilinear X z
  unfold placementCovariant placementTangent
  rw [placement_connection_difference sx (da.smul dw) live,placement_connection_difference sx dw live,
    (da.hasFDerivAt.smul dw.hasFDerivAt).fderiv,←eq,←eq,map_smul]
  simp [ContinuousLinearMap.smulRight_apply,smul_add,add_assoc,add_comm,add_left_comm]

/-- Pointwise torsion freeness and metric compatibility in a Cartesian
frame, expressed on all constant vector tests of the connection correction. -/
def PlacementConnectionConditions (X : V→V) (z : V) (A : V→V→V) : Prop :=
  (∀ u v,A u v=A v u) ∧ ∀ u v t,fderiv ℝ (fun y=>placementPair X y v t) z u=
    placementPair X z (A u v) t+placementPair X z v (A u t)

/-- The pullback correction satisfies both defining conditions at the
actual placement gradient and Hessian. -/
theorem placement_correction_conditions {X : V→V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (live : (jac X z).det≠0) : PlacementConnectionConditions X z (placementCorrection X z) := by
  constructor
  · intro u v;exact congrArg (jac X z)⁻¹.mulVec (sx.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v)
  · intro u v t
    have cc (w : V) : placementCovariant X (fun _=>w) z u=placementCorrection X z u w := by
      unfold placementCovariant placementTangent;rw [placement_connection_difference sx (differentiableAt_const _) live]
      simp
    simpa only [cc] using placement_metric_compatible sx live (V₁:=fun _=>v) (V₂:=fun _=>t)
      (differentiableAt_const _) (differentiableAt_const _) u

/-- Appendix A's Koszul comparison on all tangent triples. The three
metric readings on the right differentiate only the ruler, with the
Cartesian test vectors fixed. -/
theorem placement_koszul_reading {X : V→V} {z : V} {A : V→V→V} (h : PlacementConnectionConditions X z A)
    (u v t : V) : 2*placementPair X z (A u v) t=
    fderiv ℝ (fun y=>placementPair X y v t) z u+fderiv ℝ (fun y=>placementPair X y u t) z v-
    fderiv ℝ (fun y=>placementPair X y u v) z t := by
  have sym (a b : V) : placementPair X z a b=placementPair X z b a:=dotProduct_comm ..
  rw [h.2,h.2,h.2,h.1 v u,h.1 t u,h.1 t v,sym (A u t) v,sym (A u v) t]
  linarith [sym t (A u v)]

/-- The two pointwise Levi-Civita conditions characterize a unique
connection correction. The proof tests every tangent triple and uses the
positive definite pullback pairing to identify the vector itself. -/
theorem placement_levi_civita_unique {X : V→V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (live : (jac X z).det≠0) : ∃! A,PlacementConnectionConditions X z A := by
  have canon:=placement_correction_conditions sx live
  refine ⟨placementCorrection X z,canon,?_⟩
  intro A h;funext u v
  let w:=A u v-placementCorrection X z u v
  have eq (t : V) : placementPair X z (A u v) t=placementPair X z (placementCorrection X z u v) t := by
    linarith only [placement_koszul_reading h u v t,placement_koszul_reading canon u v t]
  have zero : dotProduct (fderiv ℝ X z w) (fderiv ℝ X z w)=0 := by
    conv_lhs => arg 1;rw [show w=A u v-placementCorrection X z u v from rfl,map_sub]
    rw [sub_dotProduct];exact sub_eq_zero.mpr (eq w)
  have van:=dotProduct_self_eq_zero.mp zero
  apply sub_eq_zero.mp
  have inj:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr live))
  apply inj
  simpa only [mat_action,map_zero] using van

end
end Ericksen.Variable
