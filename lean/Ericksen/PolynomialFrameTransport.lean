import Ericksen.DeterminedPolynomialAnalytic
namespace Ericksen.OneTwist
open Set Filter Topology MvPolynomial
noncomputable section

/-- Append a transported frame column to a determined polynomial state.
Its connection coefficients may be arbitrary polynomials in that state.
The initial frame and the rank of the state map are unrestricted. -/
theorem analytic_polynomial_frame_transport {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {P : ι → κ → MvPolynomial κ ℝ} {S : (ι→ℝ) → κ→ℝ} {z : ι→ℝ}
    (law : ∀ᶠ y in 𝓝 z,netPolynomialLaw P S y)
    (Q : ι→μ→μ→MvPolynomial κ ℝ) (T : (ι→ℝ)→μ→ℝ)
    (frame : ∀ᶠ y in 𝓝 z,∀ j,DifferentiableAt ℝ (fun x=>T x j) y ∧
      ∀ h,fderiv ℝ (fun x=>T x j) y h=∑ i,h i*∑ k,eval (S y) (Q i j k)*T y k) :
    AnalyticAt ℝ T z := by
  classical
  let U (y : ι→ℝ) := Sum.elim (S y) (T y)
  let R (i : ι) : κ ⊕ μ → MvPolynomial (κ ⊕ μ) ℝ :=
    Sum.elim (fun j=>rename Sum.inl (P i j)) (fun j=>∑ k,rename Sum.inl (Q i j k)*X (Sum.inr k))
  have combined : ∀ᶠ y in 𝓝 z,netPolynomialLaw R U y := by
    filter_upwards [law,frame] with y hy fy
    intro j
    cases j with
    | inl j =>
      refine ⟨(hy j).1,fun h=>(hy j).2 h |>.trans ?_⟩
      simp [R,U,eval_rename,Function.comp_def]
    | inr j =>
      refine ⟨(fy j).1,fun h=>(fy j).2 h |>.trans ?_⟩
      simp [R,U,eval_rename,Function.comp_def]
  exact analyticAt_pi_iff.mpr fun j=>analyticAt_pi_iff.mp (analytic_of_net_polynomial_law combined) (Sum.inr j)
end
end Ericksen.OneTwist
