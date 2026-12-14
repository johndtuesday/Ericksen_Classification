import Ericksen.CartesianNetAnalytic
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The minus-rate metric Lie equation tested on constant coordinate vectors. -/
def netMetricRate (L : Fin 3 → V → ℝ) (w : V) (X : V → V) (γ : ℝ) (y : V) : Prop :=
  ∀ u v : V, fderiv ℝ (fun t => netMetric L w t u v) y (X y) +
    netMetric L w y (fderiv ℝ X y u) v + netMetric L w y u (fderiv ℝ X y v) =
    -2 * γ * netMetric L w y u v

/-- A differentiable field obeying the same minus-rate equation for the
unit and weighted metrics at the specified point. -/
def netCommonRate (L : Fin 3 → V → ℝ) (w : V) (X : V → V) (γ : ℝ) (y : V) : Prop :=
  DifferentiableAt ℝ X y ∧ ∀ t : V, t = (fun _ => 1) ∨ t = w → netMetricRate L t X γ y

/-- The diagonal coordinate derivative prescribed by the unit metric. -/
def netAxisRate (L : Fin 3 → V → ℝ) (X : V → V) (γ : ℝ) (i : Fin 3) (y : V) : ℝ :=
  -γ - along X (L i) y

/-- Testing the right argument on a coordinate axis reads one metric entry. -/
theorem net_metric_right_axis (L : Fin 3 → V → ℝ) (w y u : V) (i : Fin 3) :
    netMetric L w y u (basisVector i) = w i * Real.exp (2*L i y) * u i := by
  simp [netMetric,basisVector,mul_ite]

/-- Testing the left argument on a coordinate axis reads one metric entry. -/
theorem net_metric_left_axis (L : Fin 3 → V → ℝ) (w y u : V) (i : Fin 3) :
    netMetric L w y (basisVector i) u = w i * Real.exp (2*L i y) * u i := by
  simp [netMetric,basisVector,mul_ite,ite_mul]

/-- One metric supplies a linear relation between the two mixed entries.
The differentiated metric component is identically zero. -/
theorem net_metric_mixed_rate {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (rate : netMetricRate L w X γ y) {i j : Fin 3} (ne : i ≠ j) :
    w j * Real.exp (2*L j y) * pd i X y j + w i * Real.exp (2*L i y) * pd j X y i = 0 := by
  have zero (t : V) : netMetric L w t (basisVector i) (basisVector j) = 0 := by
    simp [net_metric_right_axis,basisVector,Ne.symm ne]
  simpa only [zero,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,zero_add,mul_zero,
    net_metric_right_axis,net_metric_left_axis,pd] using rate (basisVector i) (basisVector j)

/-- Distinct weights separate the two mixed entries even at a zero of the field. -/
theorem net_common_mixed_zero {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (inj : Function.Injective w) (rate : netCommonRate L w X γ y) {i j : Fin 3} (ne : i ≠ j) :
    pd i X y j = 0 := by
  have one := net_metric_mixed_rate (rate.2 _ (Or.inl rfl)) ne
  simp only [one_mul] at one
  have two := net_metric_mixed_rate (rate.2 _ (Or.inr rfl)) ne
  have van : (w j-w i) * (Real.exp (2*L j y)*pd i X y j) = 0 := by
    linear_combination two - w i * one
  exact (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_left (sub_ne_zero.mpr (inj.ne ne.symm)))).resolve_left
    (Real.exp_ne_zero _)

/-- The diagonal test of the unit metric gives the diagonal derivative,
including the change of the logarithmic length along the field. -/
theorem net_metric_diagonal_rate {L : Fin 3 → V → ℝ} {y : V} {X : V → V} {γ : ℝ}
    (i : Fin 3) (h : DifferentiableAt ℝ (L i) y) (rate : netMetricRate L (fun _=>1) X γ y) :
    pd i X y i = netAxisRate L X γ i y := by
  have axis (t : V) : netMetric L (fun _=>1) t (basisVector i) (basisVector i) = Real.exp (2*L i t) := by
    simp [net_metric_right_axis,basisVector]
  have eq := rate (basisVector i) (basisVector i)
  simp only [axis,net_metric_left_axis,net_metric_right_axis,one_mul] at eq
  rw [((h.hasFDerivAt.const_mul 2).exp).fderiv] at eq
  simp [netAxisRate,along,pd,ContinuousLinearMap.smul_apply,smul_eq_mul] at eq ⊢
  apply (mul_left_cancel₀ (Real.exp_ne_zero (2*L i y)))
  linarith only [eq]

/-- The full Cartesian derivative preserves every coordinate line. This
uses differentiability of the logarithms and distinctness of the weights. -/
theorem net_common_axis_derivative {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) :
    pd i X y = netAxisRate L X γ i y • basisVector i := by
  ext j
  by_cases eq : i=j
  · subst j; simpa [basisVector] using net_metric_diagonal_rate i (reg i) (rate.2 _ (Or.inl rfl))
  · simpa [basisVector,Ne.symm eq] using net_common_mixed_zero inj rate eq
end
end Ericksen.OneTwist
