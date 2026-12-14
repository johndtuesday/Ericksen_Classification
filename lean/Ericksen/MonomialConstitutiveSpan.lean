import Ericksen.SixConstitutiveCriterion

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A real monomial in the two strain invariants, including pure powers. -/
def invariantMonomial (m n : ℕ) (q : Pair) : ℝ := (q 0)^m*(q 1)^n

/-- The nine bidegrees of positive total degree at most three, in
increasing degree and then decreasing first exponent. -/
def nineTrialDegrees : Fin 9 → ℕ × ℕ := ![(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]

/-- Each of the nine trials is smooth on the entire invariant plane. -/
theorem invariant_monomial_smooth (m n : ℕ) : ContDiff ℝ ∞ (invariantMonomial m n) := by
  have coord (i : Fin 2) : ContDiff ℝ ∞ (fun q : Pair=>q i) := (ContinuousLinearMap.proj i : Pair→L[ℝ]ℝ).contDiff
  exact ((coord 0).pow m).mul ((coord 1).pow n)

/-- Constant real coefficients expressing the six tests in terms of the
nine ordinary monomials, including their factorial normalizations. -/
def sixMonomialCoefficients (i : Fin 6) : Fin 9→ℝ :=
  (![![1,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0],![0,0,1/2,0,-1/2,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0],![0,0,0,0,0,1/6,0,-1/2,0],![0,0,0,0,0,0,1/2,0,-1/6]] : Fin 6→Fin 9→ℝ) i

/-- Exact polynomial span of the six real test laws at all invariant
pairs, independently of the placement. -/
theorem six_trials_in_monomial_span (i : Fin 6) (q : Pair) :
    sixTrialEnergy i q=∑ k,sixMonomialCoefficients i k*invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2 q := by
  fin_cases i <;> simp [Fin.sum_univ_succ,sixTrialEnergy,sixMonomialCoefficients,nineTrialDegrees,invariantMonomial] <;> ring

/-- The Cartesian elastic tensor respects constant linear combinations
of differentiable constitutive laws, including their signs and factor two. -/
theorem elastic_constant_combination {n : ℕ} (c : Chart) (W : Fin n→Pair→ℝ) (a : Fin n→ℝ) (y : V)
    (dw : ∀ l,DifferentiableAt ℝ (W l) (tracePair (spatialB c y))) :
    elastic c (fun q=>∑ l,a l*W l q) y=∑ l,a l • elastic c (W l) y := by
  let q:=tracePair (spatialB c y)
  have der (i : Fin 2) : fderiv ℝ (fun q=>∑ l,a l*W l q) q (basisVector i)=
      ∑ l,a l*fderiv ℝ (W l) q (basisVector i) := by
    rw [fderiv_sum (fun l _=>(dw l).const_mul (a l)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro l _;rw [fderiv_const_mul (dw l)];rfl
  ext j k
  simp only [elastic,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  change (2*fderiv ℝ _ q _)*_-(2*fderiv ℝ _ q _)*_=_
  rw [der,der,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro l _;ring

/-- A smooth constitutive law gives smooth stress entries on the physical target, as needed for superposition of balances. -/
theorem smooth_law_stress_entries (c : Chart) {W : Pair→ℝ} (sw : ContDiff ℝ ∞ W) {y : V}
    (hy : y∈c.target) (j k : Fin 3) : ContDiffAt ℝ ∞ (fun x=>elastic c W x j k) y := by
  have dd (i : Fin 2) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ W (tracePair (spatialB c x)) (basisVector i)) y :=
    ((sw.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=basisVector i))).comp _ (tracePair_smooth c y hy)
  obtain ⟨s,t⟩:=strain_entries_smooth c y hy j k
  exact ((contDiffAt_const.mul (dd 0)).mul s).sub ((contDiffAt_const.mul (dd 1)).mul t)

end
end Ericksen.Variable
