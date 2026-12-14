import Ericksen.FullyCoupledSimilarityExclusion
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
noncomputable section

/-- The frame bracket of weight γ determines the whole Cartesian column
of the field derivative, including the variation of the Lamé length. -/
theorem net_axis_derivative_of_bracket {L : Fin 3 → V → ℝ} {X : V → V} {y : V} {γ : ℝ}
    (i : Fin 3) (reg : DifferentiableAt ℝ (L i) y)
    (eq : bracket X (netFrameField L i) y=γ • netFrameField L i y) :
    pd i X y=netAxisRate L X γ i y • basisVector i := by
  unfold bracket netFrameField at eq
  rw [(reg.hasFDerivAt.neg.exp.smul_const (basisVector i)).fderiv,map_smul] at eq
  funext j
  have h:=congrFun eq j
  simp [netAxisRate,along,pd,Pi.smul_apply,smul_eq_mul] at h ⊢
  apply mul_left_cancel₀ (Real.exp_ne_zero (-L i y))
  linear_combination -h

/-- A field with the stated principal brackets satisfies the metric Lie
equation for every constant diagonal reweighting of the physical ruler. -/
theorem net_metric_rate_of_frame_brackets {L : Fin 3 → V → ℝ} {X : V → V} {y : V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (br : ∀ i,bracket X (netFrameField L i) y=γ • netFrameField L i y)
    (w : V) : netMetricRate L w X γ y := by
  have col:=fun i=>net_axis_derivative_of_bracket i (reg i) (br i)
  have action (v : V) (i : Fin 3) : fderiv ℝ X y v i=netAxisRate L X γ i y*v i := by
    have linear : fderiv ℝ X y v=∑ j,v j • pd j X y := by
      conv_lhs => arg 2; rw [←basis_sum v]
      simp [pd]
    rw [linear,Finset.sum_apply];simp only [col,Pi.smul_apply,smul_eq_mul]
    simp [basisVector,mul_ite,mul_comm]
  intro u v
  have jet:=HasFDerivAt.sum (u:=Finset.univ) fun (i : Fin 3) _=>
    (((((reg i).hasFDerivAt.const_mul 2).exp).const_mul (w i)).mul_const (u i)).mul_const (v i)
  change fderiv ℝ (fun z=>∑ i,w i*Real.exp (2*L i z)*u i*v i) y (X y)+_+_=_
  rw [jet.fderiv]
  simp only [netMetric,ContinuousLinearMap.sum_apply,←Finset.sum_add_distrib,Finset.mul_sum,action]
  apply Finset.sum_congr rfl;intro i _
  simp [netAxisRate,along,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Brackets for a basis with constant nonzero direction divisors give
the common rate for the original unit and reweighted metrics. -/
theorem net_common_of_normalized_brackets {L : Fin 3 → V → ℝ} {X : V → V} {y : V} {γ A C : ℝ}
    (na : A≠0) (nc : C≠0) (reg : ∀ i,DifferentiableAt ℝ (L i) y) (dx : DifferentiableAt ℝ X y)
    (br : ∀ i,bracket X (normalizedNetField L A C i) y=γ • normalizedNetField L A C i y)
    (w : V) : netCommonRate L w X γ y := by
  refine ⟨dx,fun t _=>net_metric_rate_of_frame_brackets reg (fun i=>?_) t⟩
  let c:=(netDirectionScales A C i)⁻¹
  have unit : c≠0:=inv_ne_zero (by fin_cases i;exact na;exact nc;exact one_ne_zero)
  have de : DifferentiableAt ℝ (netFrameField L i) y:=(reg i).neg.exp.smul_const _
  have eq:=net_constant_bracket dx de 1 c
  simp only [one_smul,one_mul] at eq
  have h:=br i
  change bracket X (fun z=>c • netFrameField L i z) y=γ • c • netFrameField L i y at h
  rw [eq,smul_comm γ c] at h
  exact (smul_right_injective _ unit) h
end
end Ericksen.OneTwist
