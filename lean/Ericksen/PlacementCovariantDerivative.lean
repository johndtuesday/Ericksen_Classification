import Ericksen.CartesianMetricDifference
import Ericksen.PlaneDevelopment
import Ericksen.TiltKilling

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

open Ericksen.Local.Cartesian

/-- A material tangent field expressed by the placement differential in
spatial Cartesian components, as a function of its material label. -/
def placementTangent (X W : V→V) (z : V) : V := fderiv ℝ X z (W z)

/-- Physical metric pairing pulled back by the actual placement gradient. -/
def placementPair (X : V→V) (z u v : V) : ℝ := dot (fderiv ℝ X z u) (fderiv ℝ X z v)

/-- Covariant derivative along the placement: differentiate the developed
field and pull the resulting Cartesian vector back by the inverse gradient. -/
def placementCovariant (X W : V→V) (z u : V) : V :=
  (jac X z)⁻¹.mulVec (fderiv ℝ (placementTangent X W) z u)

/-- Developing the covariant derivative gives the actual Cartesian
derivative of the developed field. -/
theorem develop_placement_covariant {X : V→V} {z : V} (live : (jac X z).det≠0) (W : V→V) (u : V) :
    fderiv ℝ X z (placementCovariant X W z u)=fderiv ℝ (placementTangent X W) z u := by
  rw [←mat_action,placementCovariant,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr live),one_mulVec]

/-- The differential of a C¹ placement stays nonsingular in a neighborhood
of an invertible marked gradient. -/
theorem placement_gradient_regular_near {X : V→V} {z : V} (sx : ContDiffAt ℝ 1 X z)
    (live : (jac X z).det≠0) : ∀ᶠ y in 𝓝 z,(jac X y).det≠0 := by
  have ct : ContinuousAt (jac X) z := continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>
    ((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff.contDiffAt.comp z
      ((sx.fderiv_right (m:=0) (by decide)).clm_apply (g:=fun _ : V=>basisVector j) contDiffAt_const)).continuousAt
  exact (continuous_id.matrix_det.continuousAt.comp ct).eventually_ne live

/-- Torsion vanishes for the pullback connection on actual vector fields.
The right side is their Cartesian Lie bracket, including both derivatives. -/
theorem placement_torsion_free {X U W : V→V} {z : V} (sx : ContDiffAt ℝ 2 X z) (live : (jac X z).det≠0)
    (du : DifferentiableAt ℝ U z) (dw : DifferentiableAt ℝ W z) :
    placementCovariant X W z (U z)-placementCovariant X U z (W z)=Ericksen.Compatibility.bracket U W z := by
  have sym:=sx.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (U z) (W z)
  have c : placementCorrection X z (U z) (W z)=placementCorrection X z (W z) (U z) :=
    congrArg (jac X z)⁻¹.mulVec sym
  unfold placementCovariant placementTangent Ericksen.Compatibility.bracket
  rw [placement_connection_difference sx dw live,placement_connection_difference sx du live,c]
  abel

/-- The pulled-back derivative is compatible with the measured metric
on arbitrary differentiable material vector fields. -/
theorem placement_metric_compatible {X V₁ V₂ : V→V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (live : (jac X z).det≠0) (s₁ : DifferentiableAt ℝ V₁ z) (s₂ : DifferentiableAt ℝ V₂ z) (u : V) :
    fderiv ℝ (fun y=>placementPair X y (V₁ y) (V₂ y)) z u=
      placementPair X z (placementCovariant X V₁ z u) (V₂ z)+
      placementPair X z (V₁ z) (placementCovariant X V₂ z u) := by
  have d (W : V→V) (s : DifferentiableAt ℝ W z) : DifferentiableAt ℝ (placementTangent X W) z :=
    ((sx.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply s
  have h:=Ericksen.Tilt.dot_derivative (fun _=>u) (placementTangent X V₁) (placementTangent X V₂) (d _ s₁) (d _ s₂)
  unfold placementPair
  rw [develop_placement_covariant live,develop_placement_covariant live]
  exact h

/-- Pulling back the current derivative on its spatial chart agrees with
the material covariant derivative, using the actual inverse coordinate map. -/
theorem placement_spatial_connection {X W : V→V} {z : V} (sx : ContDiffAt ℝ 2 X z) (live : (jac X z).det≠0)
    (dw : DifferentiableAt ℝ W z) :
    ∃ e : PartialHomeomorph V V,(e : V→V)=X ∧ z∈e.source ∧
      ∀ u,placementCovariant X W z u=(jac X z)⁻¹.mulVec
        (fderiv ℝ (placementTangent X W ∘ e.symm) (X z) (fderiv ℝ X z u)) := by
  obtain ⟨e,coe,mem,inv⟩:=regular_parameters sx live
  have back : e.symm (X z)=z := coe ▸ e.left_inv mem
  have dt : DifferentiableAt ℝ (placementTangent X W) z :=
    ((sx.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply dw
  have d := (back ▸ dt).comp (X z) (inv.differentiableAt (by decide))
  have germ : (placementTangent X W ∘ e.symm) ∘ X =ᶠ[𝓝 z] placementTangent X W := by
    filter_upwards [e.open_source.mem_nhds mem] with y hy
    exact congrArg (placementTangent X W) (coe ▸ e.left_inv hy)
  have eq:=germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z d (sx.differentiableAt (by decide))] at eq
  exact ⟨e,coe,mem,fun u=>congrArg (jac X z)⁻¹.mulVec (DFunLike.congr_fun eq u).symm⟩

end
end Ericksen.Variable
