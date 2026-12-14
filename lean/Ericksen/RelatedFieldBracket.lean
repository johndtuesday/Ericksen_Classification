import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology

/-- Differentiate a field related by a C² map. This only uses the
pushforward identity as a germ at the mark. -/
theorem derivative_of_related_field {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v : E → E) (V : F → F) (x : E)
    (reg : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hV : DifferentiableAt ℝ V (f x))
    (related : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (v y) = V (f y)) (w : E) :
    fderiv ℝ V (f x) (fderiv ℝ f x w) =
      fderiv ℝ f x (fderiv ℝ v x w) + fderiv ℝ (fderiv ℝ f) x w (v x) := by
  have hf := reg.differentiableAt (by norm_num)
  have hdf := (reg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have eq : fderiv ℝ (fun y => fderiv ℝ f y (v y)) x = fderiv ℝ (V ∘ f) x :=
    (show (fun y => fderiv ℝ f y (v y)) =ᶠ[𝓝 x] V ∘ f from related).fderiv_eq
  rw [fderiv_clm_apply hdf hv,fderiv_comp x hV hf] at eq
  exact (DFunLike.congr_fun eq w).symm

/-- A possibly singular C² map carries the bracket of two related
fields into their target bracket. Symmetry cancels both second derivatives. -/
theorem bracket_of_related_fields {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v w : E → E) (V W : F → F) (x : E)
    (reg : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (hV : DifferentiableAt ℝ V (f x)) (hW : DifferentiableAt ℝ W (f x))
    (pv : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (v y) = V (f y))
    (pw : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (w y) = W (f y)) :
    fderiv ℝ W (f x) (V (f x)) - fderiv ℝ V (f x) (W (f x)) =
      fderiv ℝ f x (fderiv ℝ w x (v x) - fderiv ℝ v x (w x)) := by
  rw [←pv.self_of_nhds,←pw.self_of_nhds,derivative_of_related_field f w W x reg hw hW pw,
    derivative_of_related_field f v V x reg hv hV pv,map_sub]
  have symm := reg.isSymmSndFDerivAt (by norm_num [minSmoothness])
  rw [symm.eq (v x) (w x)]
  abel

/-- A C¹ affine-bracket identity on any real set extends to its closure. -/
theorem affine_bracket_on_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (R Z : E → E) (hr : ContDiff ℝ 1 R) (hz : ContDiff ℝ 1 Z)
    (bracket : ∀ x ∈ S, fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x) :
    ∀ x ∈ closure S, fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x := by
  exact fun _ hx => closure_minimal (t := {x | fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x})
    (fun x h => bracket x h) (isClosed_eq (((hz.continuous_fderiv le_rfl).clm_apply hr.continuous).sub
      ((hr.continuous_fderiv le_rfl).clm_apply hz.continuous)) hz.continuous) hx

end
end Ericksen.Plane
