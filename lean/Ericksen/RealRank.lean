import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

namespace Ericksen.RealRank
noncomputable section
open Set Filter Topology MvPolynomial

/-- Real neighborhoods are uniqueness sets even for polynomials with complex coefficients. -/
theorem real_open_identity {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (a : Fin n → ℝ)
    (h : ∀ᶠ y in 𝓝 a, eval (fun j => (y j : ℂ)) p = 0) : p = 0 := by
  classical
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp h
  choose T hT card using fun i : Fin n =>
    (infinite_of_mem_nhds (a i) (Metric.ball_mem_nhds _ hε)).exists_subset_card_eq (p.degreeOf i + 1)
  let emb : ℝ ↪ ℂ := ⟨_,Complex.ofReal_injective⟩
  apply eq_zero_of_eval_zero_at_prod_finset p (fun i => (T i).map emb)
  · intro i; simp [card]
  · intro x hx
    choose y mem eq using fun i => Finset.mem_map.mp (hx i)
    have ball : y ∈ Metric.ball a ε := (dist_pi_lt_iff hε).mpr (fun i => hT i (mem i))
    simpa only [← funext eq] using sub ball

/-- Complex polynomial representing a real linear measurement. -/
private def linearReading {n k : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (i : Fin k) : MvPolynomial (Fin n) ℂ :=
  ∑ j, C ((L (Pi.single j 1) i : ℝ) : ℂ) * X j

private theorem eval_linear {n k : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (y : Fin n → ℝ) (i : Fin k) :
    eval (fun j => (y j : ℂ)) (linearReading L i) = (L y i : ℂ) := by
  classical
  have hd : (∑ j, y j • (Pi.single j 1 : Fin n → ℝ)) = y := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  have val := congrArg (fun v => L v i) hd
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at val
  simp [linearReading,← val,mul_comm]

/-- A full-rank real germ in a complex zero set forces at least k algebraically
independent functions in its affine coordinate ring, at singular points as well. -/
theorem dimension_of_injective_derivative {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (f : (Fin k → ℝ) → Fin n → ℝ) (a : Fin k → ℝ)
    (D : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)) (hd : HasStrictFDerivAt f D a)
    (inj : Function.Injective D)
    (van : ∀ᶠ u in 𝓝 a, ∀ Q ∈ I, eval (fun j => (f u j : ℂ)) Q = 0) :
    (k : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
  obtain ⟨L,left⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A := L.toContinuousLinearMap
  have inv (v) : A (D v) = v := DFunLike.congr_fun left v
  have nh := (A.hasStrictFDerivAt.comp a hd).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (fun v => ⟨v,inv v⟩))
  let quotient := Ideal.Quotient.mkₐ ℂ I
  have indep : AlgebraicIndependent ℂ (fun i => quotient (linearReading L i)) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    have hin : aeval (linearReading L) p ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (comp_aeval_apply _ quotient _).trans hp
    apply real_open_identity p (A (f a))
    rw [← nh]
    change ∀ᶠ u in 𝓝 a, eval (fun i => (A (f u) i : ℂ)) p = 0
    filter_upwards [van] with u hu
    have hz := hu _ hin
    have he := comp_aeval_apply (linearReading L) (aeval (R := ℂ) (fun j => (f u j : ℂ))) p
    have zero := he.symm.trans hz
    change eval (fun i => eval (fun j => (f u j : ℂ)) (linearReading L i)) p = 0 at zero
    simpa only [eval_linear] using zero
  simpa using indep.cardinalMk_le_trdeg

end
end Ericksen.RealRank
