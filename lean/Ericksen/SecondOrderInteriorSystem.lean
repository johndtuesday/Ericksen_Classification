import Ericksen.ScalarPressureEquation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The displacement and scalar-pressure residual after eliminating the
third derivatives by differentiating unit volume. All arguments have
order at most two in the four unknowns. -/
def secondOrderResidual (J : Mat) (H : Fin 3→Mat) (lap g : V) (K : Mat) : V×ℝ :=
  (lap-J.adjugate.transpose.mulVec g,matrixPair (pressurePrincipalMatrix J) K+pressureLowerTerms J H g)

/-- Every C³/C² solution of the original constrained mixed equations
satisfies the second-order system on a whole neighborhood of the mark. -/
theorem mixed_gives_second_order {F : V→V} {P : V→ℝ} {x : V} (s : ContDiffAt ℝ 3 F x)
    (p : ContDiffAt ℝ 2 P x) (sys : ∀ᶠ y in 𝓝 x,
      mixedResidual (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0)) :
    ∀ᶠ y in 𝓝 x,secondOrderResidual (chartJac F y) (fun j=>matrixPartial j (chartJac F) y)
      (placementLaplacian F y) (fun j=>partialD j P y) (fun i j=>partialD j (partialD i P) y)=(0,0) := by
  filter_upwards [s.eventually (by decide),p.eventually (by decide),sys.eventually_nhds] with y sf sp eq
  have first := congrArg Prod.fst eq.self_of_nhds
  exact Prod.ext first (scalar_pressure_equation sf sp eq)

/-- The pressure principal matrix is symmetric and its quadratic form
is exactly the squared length of the cofactor acting on the covector. -/
theorem pressure_matrix_gram (J : Mat) (ξ : V) :
    (pressurePrincipalMatrix J).transpose=pressurePrincipalMatrix J ∧
    dot ξ ((pressurePrincipalMatrix J).mulVec ξ)=dot (J.adjugate.transpose.mulVec ξ) (J.adjugate.transpose.mulVec ξ) := by
  constructor
  · simp [pressurePrincipalMatrix,transpose_mul]
  · simp only [pressurePrincipalMatrix,dot,Matrix.mulVec,dotProduct,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three];ring

/-- A single positive coefficient gives the scalar pressure ellipticity
bound on a physical ball for every real covector. -/
theorem uniform_pressure_ellipticity {F : V→V} {x : V} (s : ContDiffAt ℝ 3 F x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1) :
    ∃ r c : ℝ,0<r ∧ 0<c ∧ ∀ y∈Metric.ball x r,∀ ξ : V,
      c*dot ξ ξ ≤ dot ξ ((pressurePrincipalMatrix (chartJac F y)).mulVec ξ) := by
  obtain ⟨r,c,pr,pc,b⟩:=uniform_mixed_symbol_lower_bound s vol
  refine ⟨r,c,pr,pc,fun y hy ξ=>?_⟩
  rw [(pressure_matrix_gram ..).2]
  have h:=b y hy ξ
  rw [mixed_symbol_det] at h
  by_cases zero : ξ=0
  · simp [zero,dot]
  · have pos : 0<dot ξ ξ := lt_of_le_of_ne (Finset.sum_nonneg fun k _=>mul_self_nonneg _)
        (fun h=>zero (dotProduct_self_eq_zero.mp h.symm))
    apply le_of_mul_le_mul_left (a:=(dot ξ ξ)^2) _ (sq_pos_of_pos pos)
    calc
      _ = c*(dot ξ ξ)^3 := by ring
      _ ≤ _ := h

/-- The remaining interior estimate can instead be proved on the
unconstrained second-order system, with unit volume at the mark. Its
pressure principal part is scalar uniformly elliptic on a smaller ball. -/
def secondOrderFactorialInterior : Prop :=
  ∀ (F : V→V) (P : V→ℝ) (x : V),ContDiffAt ℝ 3 F x → ContDiffAt ℝ 2 P x →
    (chartJac F x).det=1 →
    (∀ᶠ y in 𝓝 x,secondOrderResidual (chartJac F y) (fun j=>matrixPartial j (chartJac F) y)
      (placementLaplacian F y) (fun j=>partialD j P y) (fun i j=>partialD j (partialD i P) y)=(0,0)) →
    ∃ r C A : ℝ,0<r ∧ 0≤C ∧ 0<A ∧ ContDiffOn ℝ ∞ F (Metric.ball x r) ∧
      ∀ z∈Metric.ball x r,∀ n : ℕ,‖iteratedFDeriv ℝ n F z‖≤C*(n.factorial:ℝ)*A^n

/-- An interior estimate for the second-order system discharges the
preceding release’s precise factorial estimate for the original mixed PDE. -/
theorem mixed_estimate_of_second_order (est : secondOrderFactorialInterior) : mixedFactorialInteriorEstimates := by
  intro F P x s p eq
  exact est F P x s p (sub_eq_zero.mp (congrArg Prod.snd eq.self_of_nhds)) (mixed_gives_second_order s p eq)

end
end Ericksen.Variable
