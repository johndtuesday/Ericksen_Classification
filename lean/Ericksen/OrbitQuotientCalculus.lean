import Ericksen.PhaseSystem

namespace Ericksen.OneTwist
open Ericksen.Phase Ericksen.Local Filter Topology
open scoped ContDiff
noncomputable section

/-- The two mixed partials in the orbit labels commute for a twice differentiable (C²) scalar. -/
theorem mixed_partials {f : P → ℝ} {z : P} (h : ContDiffAt ℝ 2 f z) (i j : Fin 2) :
    partial₂ i (partial₂ j f) z = partial₂ j (partial₂ i f) z := by
  have dd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have jet (a b : Fin 2) : partial₂ a (partial₂ b f) z =
      fderiv ℝ (fderiv ℝ f) z (basisVector a) (basisVector b) := by
    unfold partial₂
    rw [fderiv_clm_apply dd (differentiableAt_const (basisVector b))]
    simp
  rw [jet, jet]
  exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- A first partial of a C² orbit profile is differentiable at the marked point. -/
theorem partial_differentiable {f : P → ℝ} {z : P} (h : ContDiffAt ℝ 2 f z) (i : Fin 2) :
    DifferentiableAt ℝ (partial₂ i f) z :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

/-- Product rule for a scalar partial in the orbit chart. -/
theorem partial_product {f g : P → ℝ} {z : P} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : Fin 2) :
    partial₂ i (fun y => f y * g y) z = partial₂ i f z * g z + f z * partial₂ i g z := by
  simp [partial₂, fderiv_mul hf hg]; ring

/-- A constant multiple of an exponential of two measured logarithms has its
directional derivative given by the measured logarithmic rate. -/
theorem partial_exp_weight {u v : P → ℝ} {z : P} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (i : Fin 2) (C a b : ℝ) :
    partial₂ i (fun y => C * Real.exp (a*u y + b*v y)) z =
      (a*partial₂ i u z + b*partial₂ i v z) * (C * Real.exp (a*u z + b*v z)) := by
  have h := (((hu.hasFDerivAt.const_mul a).add (hv.hasFDerivAt.const_mul b)).exp).const_mul C
  unfold partial₂
  rw [h.fderiv]
  simp; ring

/-- A germ equality of scalar fields gives the same measured derivative. -/
theorem partial_germ {f g : P → ℝ} {z : P} (h : f =ᶠ[𝓝 z] g) (i : Fin 2) :
    partial₂ i f z = partial₂ i g z := DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) _

end
end Ericksen.OneTwist
