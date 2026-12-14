import Ericksen.MonomialConstitutiveSpan

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The nine monomial pressures give a pressure for each of the six
real tests. The pressure combination uses exactly the coefficients of
the energy and can be different for each test. -/
theorem monomial_pressures_give_six {c : Chart} {z : V} (hz : z∈c.target)
    (tests : ∀ m n : ℕ, 1≤m+n → m+n≤3 → ∃ p : V→ℝ, pressureBalances (elastic c (invariantMonomial m n)) p z) :
    ∀ i : Fin 6,∃ p : V→ℝ, pressureBalances (elastic c (sixTrialEnergy i)) p z := by
  let W:=fun k=>invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2
  have smooth (k : Fin 9) : ContDiff ℝ ∞ (W k) := invariant_monomial_smooth _ _
  have each (k : Fin 9) : ∃ p : V→ℝ,pressureBalances (elastic c (W k)) p z :=
    tests _ _ (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  choose p bal using each
  intro i
  have reg : ∀ᶠ y in 𝓝 z, ∀ l j k,DifferentiableAt ℝ (fun x=>elastic c (W l) x j k) y :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hz) fun y hy l j k=>(smooth_law_stress_entries c (smooth l) hy j k).differentiableAt (by simp)
  have row:=combine_pressure_germs (fun l=>elastic c (W l)) p (sixMonomialCoefficients i) reg bal
  refine ⟨_,pressure_of_stress_germ (Filter.Eventually.of_forall fun y=>?_) row⟩
  have eq : sixTrialEnergy i = fun q=>∑ k,sixMonomialCoefficients i k*W k q := funext (six_trials_in_monomial_span i)
  rw [eq];exact (elastic_constant_combination c W _ y (fun k=>(smooth k).differentiable (by simp) _)).symm

/-- Lemma 9.3, the nine-monomial equilibrium criterion on a smooth
isochoric local chart. Every positive total degree up to three is
quantified. The converse is for every C³ energy on its own open domain. -/
theorem incompressible_iff_nine_monomial_pressures (c : Chart) :
    incompressible c ↔ isochoric c ∧ ∀ m n : ℕ,1≤m+n → m+n≤3 →
      ∃ p : V→ℝ,pressureBalances (elastic c (invariantMonomial m n)) p (placed c c.base.coords) := by
  constructor
  · intro inc
    refine ⟨inc.1,?_⟩;intro m n _ _
    obtain ⟨p,U,op,mem,_,law⟩:=inc.2 univ (invariantMonomial m n) isOpen_univ (mem_univ _)
      ((invariant_monomial_smooth m n).of_le (by decide)).contDiffOn
    exact ⟨p,Filter.mem_of_superset (op.mem_nhds mem) fun y hy=>(law y hy).2⟩
  rintro ⟨iso,tests⟩
  exact (incompressible_iff_six_trial_pressures c).mpr ⟨iso,monomial_pressures_give_six (c.mapsTo _ c.hasBase) tests⟩

end
end Ericksen.Variable
