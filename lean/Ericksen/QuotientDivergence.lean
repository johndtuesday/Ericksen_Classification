import Ericksen.GlobalRangeLiouville

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Cartesian divergence of the weighted quotient flux, for the normalized
coefficient A=M/r² in the paper. -/
def weightedFluxDivergence (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (y : P) :=
  ∑ i : Fin 2, fderiv ℝ (fun z : P => (z 0)^3*quotientFlux A ψ i z) y (basisVector i)

private theorem flux_component_differentiable {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) {y : P} (hy : 0 < y 0) (i : Fin 2) :
    DifferentiableAt ℝ (fun z : P => (z 0)^3*quotientFlux A ψ i z) y := by
  have nh : {z : P | 0 < z 0} ∈ 𝓝 y := (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy
  have jet := ((reg.contDiffAt nh).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  apply DifferentiableAt.mul
  · fun_prop
  · unfold quotientFlux
    apply DifferentiableAt.sum
    intro j _
    exact ((ha i j).contDiffAt nh |>.differentiableAt le_rfl).mul (jet.clm_apply (differentiableAt_const (basisVector j)))

/-- The weighted operator is linear in the normalized mobility at every
positive-radius point, for the actual Cartesian derivatives. -/
theorem weighted_divergence_coeff_linear {A B : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hb : ∀ i j, ContDiffOn ℝ 1 (fun y => B y i j) {y | 0 < y 0})
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (s t : ℝ) {y : P} (hy : 0 < y 0) :
    weightedFluxDivergence (fun z i j => s*B z i j+t*A z i j) ψ y =
      s*weightedFluxDivergence B ψ y + t*weightedFluxDivergence A ψ y := by
  let F := fun (B : P → Fin 2 → Fin 2 → ℝ) (i : Fin 2) (z : P) => (z 0)^3*quotientFlux B ψ i z
  have eq (i : Fin 2) : F (fun z i j => s*B z i j+t*A z i j) i = s • F B i + t • F A i := by
    funext z; simp [F,quotientFlux,Fin.sum_univ_two]; ring
  have d (i : Fin 2) : fderiv ℝ (F (fun z i j => s*B z i j+t*A z i j) i) y (basisVector i) =
      s*fderiv ℝ (F B i) y (basisVector i)+t*fderiv ℝ (F A i) y (basisVector i) := by
    have ba := (flux_component_differentiable hb reg hy i).hasFDerivAt
    have aa := (flux_component_differentiable ha reg hy i).hasFDerivAt
    rw [eq]
    exact congrArg (fun l : P →L[ℝ] ℝ => l (basisVector i)) ((ba.const_smul s).add (aa.const_smul t)).fderiv
  unfold weightedFluxDivergence
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => d i

/-- For two C² phases, the weighted divergence of the difference is the
difference of the weighted divergences throughout the positive half-plane. -/
theorem weighted_divergence_phase_sub {A : P → Fin 2 → Fin 2 → ℝ} {ψ φ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (hφ : ContDiffOn ℝ 2 φ {y | 0 < y 0})
    {y : P} (hy : 0 < y 0) :
    weightedFluxDivergence A (ψ-φ) y = weightedFluxDivergence A ψ y-weightedFluxDivergence A φ y := by
  let F := fun (φ : P → ℝ) (i : Fin 2) (z : P) => (z 0)^3*quotientFlux A φ i z
  have nh {z : P} (hz : 0 < z 0) : {q : P | 0 < q 0} ∈ 𝓝 z := (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hz
  have d (i : Fin 2) : fderiv ℝ (F (ψ-φ) i) y (basisVector i) =
      fderiv ℝ (F ψ i) y (basisVector i)-fderiv ℝ (F φ i) y (basisVector i) := by
    have same : F (ψ-φ) i =ᶠ[𝓝 y] F ψ i-F φ i := by
      filter_upwards [nh hy] with z hz
      have ds : fderiv ℝ (ψ-φ) z = fderiv ℝ ψ z-fderiv ℝ φ z := (((hψ.contDiffAt (nh hz)).differentiableAt (by norm_num)).hasFDerivAt.sub
        ((hφ.contDiffAt (nh hz)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      simp [F,quotientFlux,Fin.sum_univ_two,ds]; ring
    rw [same.fderiv_eq]
    exact congrArg (fun l : P →L[ℝ] ℝ => l (basisVector i))
      ((flux_component_differentiable ha hψ hy i).hasFDerivAt.sub (flux_component_differentiable ha hφ hy i).hasFDerivAt).fderiv
  unfold weightedFluxDivergence
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => d i

end
end Ericksen.Plane.RadialLift
