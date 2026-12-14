import Ericksen.RelatedFieldBracket
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Matrix.Notation

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

/-- Ordered half-plane fields: r times the radial or the axial coordinate direction. -/
def meridianInputField (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight ((Pi.basisFun ℝ (Fin 2)) i)

theorem meridian_input_bracket (y : Fin 2 → ℝ) :
    fderiv ℝ (meridianInputField 1) y (meridianInputField 0 y) -
      fderiv ℝ (meridianInputField 0) y (meridianInputField 1 y) = meridianInputField 1 y := by
  rw [(meridianInputField 1).fderiv,(meridianInputField 0).fderiv]
  simp [meridianInputField,Pi.basisFun_apply]

/-- The affine bracket on the closure of the normalized image only needs
a C² parametrization on positive radii, and the two actual differential readings there. -/
theorem normalized_pushforward_bracket {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ξ : (Fin 2 → ℝ) → E) (R Z : E → E)
    (smooth : ContDiffOn ℝ 2 Ξ {y | 0 < y 0}) (hr : ContDiff ℝ 1 R) (hz : ContDiff ℝ 1 Z)
    (radial : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField 0 y) = R (Ξ y))
    (axial : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField 1 y) = Z (Ξ y)) :
    ∀ x ∈ closure (Ξ '' {y | 0 < y 0}), fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x := by
  apply affine_bracket_on_closure _ R Z hr hz
  rintro _ ⟨y,hy,rfl⟩
  have near : ∀ᶠ z : Fin 2 → ℝ in 𝓝 y, 0 < z 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  rw [bracket_of_related_fields Ξ (meridianInputField 0) (meridianInputField 1) R Z y
    ((smooth y hy).contDiffAt near) (meridianInputField 0).differentiableAt (meridianInputField 1).differentiableAt
    ((hr.differentiable le_rfl) _) ((hz.differentiable le_rfl) _)
    (near.mono radial) (near.mono axial),meridian_input_bracket,axial y hy]

/-- Actual dilation and axial translation from a positive meridian mark. -/
def meridianTimePath (i : Fin 2) (y : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  if i = 0 then ![Real.exp t * y 0,y 1] else ![y 0,y 1 + t * y 0]

theorem meridian_time_path_base (i : Fin 2) (y : Fin 2 → ℝ) : meridianTimePath i y 0 = y := by
  ext j; fin_cases i <;> fin_cases j <;> simp [meridianTimePath]

theorem meridian_time_path_positive (i : Fin 2) {y : Fin 2 → ℝ} (hy : 0 < y 0) (t : ℝ) :
    0 < meridianTimePath i y t 0 := by
  fin_cases i
  · exact mul_pos (Real.exp_pos _) hy
  · exact hy

theorem meridian_time_path_derivative (i : Fin 2) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (meridianTimePath i y) (meridianInputField i (meridianTimePath i y t)) t := by
  apply hasDerivAt_pi.mpr; intro j
  fin_cases i <;> fin_cases j
  · simpa [meridianTimePath,meridianInputField,Pi.basisFun_apply] using (Real.hasDerivAt_exp t).mul_const (y 0)
  · simpa [meridianTimePath,meridianInputField,Pi.basisFun_apply] using hasDerivAt_const t (y 1)
  · simpa [meridianTimePath,meridianInputField,Pi.basisFun_apply] using hasDerivAt_const t (y 0)
  · simpa [meridianTimePath,meridianInputField,Pi.basisFun_apply] using (((hasDerivAt_id t).mul_const (y 0)).const_add (y 1))

/-- Every point of the positive-radius image has an all-real-time integral
curve in that image, even when the parametrization identifies source points. -/
theorem normalized_image_integral_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ξ : (Fin 2 → ℝ) → E) (V : E → E) (i : Fin 2)
    (smooth : DifferentiableOn ℝ Ξ {y | 0 < y 0})
    (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField i y) = V (Ξ y))
    (x : E) (hx : x ∈ Ξ '' {y | 0 < y 0}) :
    ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, γ t ∈ Ξ '' {y | 0 < y 0}) ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨Ξ ∘ meridianTimePath i y,congrArg Ξ (meridian_time_path_base i y),
    fun t => ⟨_,meridian_time_path_positive i hy t,rfl⟩,?_⟩
  intro t
  have h := meridian_time_path_positive i hy t
  have d := (smooth _ h).differentiableAt ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h)
  simpa only [Function.comp_apply,←push _ h] using d.hasFDerivAt.comp_hasDerivAt t (meridian_time_path_derivative i y t)

end
end Ericksen.Plane
