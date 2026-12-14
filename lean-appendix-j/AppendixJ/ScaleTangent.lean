import AppendixJ.ScaleChain

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Q : Type*} [Field K] [Algebra ℂ K] [CommRing Q] [Algebra ℂ Q]
variable {m : ℕ} {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} {φ : P →ₐ[ℂ] K}
variable {G : ChartImmersion Z B φ.toRingHom A h}

/-- Values of the two coefficients are determined by the coordinate
derivatives, since the two tangent columns are independent. -/
theorem tangent_separates (T : CurveTangent G) {a b c d : K}
    (same : ∀ n, a * T.δ (φ (X n)) + b * φ (eulerRows n) =
      c * T.δ (φ (X n)) + d * φ (eulerRows n)) : a = c ∧ b = d := by
  have e : G.J *ᵥ (scaleEuler m K) = fun n => φ (eulerRows n) := G.scale.symm
  let u : Option (Fin m) → K := Pi.single (some T.t) (1 : K)
  have f : G.J *ᵥ u = fun n => T.δ (φ (X n)) := by
    rw [show u = Pi.single (some T.t) (1 : K) from rfl,mulVec_single_one]
    exact funext T.slot
  have v : a • u + b • scaleEuler m K = c • u + d • scaleEuler m K := by
    apply G.injective
    simp only [mulVec_add,mulVec_smul,e,f]
    exact funext same
  exact ⟨by simpa [u,scaleEuler] using congrFun v (some T.t),
    by simpa [u,scaleEuler] using congrFun v none⟩

/-- Data of the component Lie algebra evaluated on the chosen family.
Only the coordinate readings and the quotient laws are used. -/
structure ChartAction (π : P →ₐ[ℂ] Q) (χ : Q →ₐ[ℂ] K)
    (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    (B : Matrix (Fin 17) (Fin 3) P) (φ : P →ₐ[ℂ] K) : Prop where
  onto : Function.Surjective π
  comp : ∀ p, χ (π p) = φ p
  columns : fieldMatrix π D = B.map π
  euler : ∀ n, E (π (X n)) = π (eulerRows n)
  hom : ∀ i, ⁅E,D i⁆ = D i
  lie : ∀ i j p, ⁅D i,D j⁆ p = ∑ k, π (bracketRow X i j k) * D k p

variable {π : P →ₐ[ℂ] Q} {χ : Q →ₐ[ℂ] K} {D : Fin 3 → Derivation ℂ Q Q}
variable {E : Derivation ℂ Q Q}

theorem chart_action_chain (one : m = 1) (T : CurveTangent G)
    (H : ChartAction π χ D E B φ) (i : Fin 3) (p : Q) :
    χ (D i p) = A T.t i * T.δ (χ p) + h i * χ (E p) := by
  apply quotient_weighted_chain π H.onto
  intro n
  have c : D i (π (X n)) = π (B n i) :=
    congrArg (fun M : Matrix (Fin 17) (Fin 3) Q => M n i) H.columns
  rw [c,H.euler,H.comp,H.comp,H.comp]
  exact tangent_column one T n i

/-- Both frame laws come from the same commutator on the original
component. The horizontal and vertical equations are read separately. -/
theorem tangent_bracket (one : m = 1) (T : CurveTangent G)
    (H : ChartAction π χ D E B φ) (i j : Fin 3) :
    A T.t i * T.δ (A T.t j) - A T.t j * T.δ (A T.t i) +
      h i * A T.t j - h j * A T.t i = ∑ k, φ (bracketRow X i j k) * A T.t k ∧
    A T.t i * T.δ (h j) - A T.t j * T.δ (h i) = ∑ k, φ (bracketRow X i j k) * h k := by
  apply tangent_separates T
  intro n
  have e := weighted_commutator χ _ _ _ _ _ _ _ _ (chart_action_chain one T H i)
    (chart_action_chain one T H j) (H.hom i) (H.hom j) (π (X n))
  rw [H.lie,H.euler,H.comp,H.comp,map_sum] at e
  rw [← e,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,H.comp,chart_action_chain one T H k,H.euler,H.comp,H.comp]
  ring

theorem bracketRow_skew (i j k : Fin 3) :
    bracketRow X i j k = -bracketRow X j i k := by
  fin_cases i <;> fin_cases j <;> simp [bracketRow]

noncomputable def tangentFrame (one : m = 1) (T : CurveTangent G)
    (H : ChartAction π χ D E B φ) : CurveFrame K where
  D i := A T.t i • T.δ
  h := h
  b i j k := φ (bracketRow X i j k)
  skew i j k := by rw [bracketRow_skew i j k,map_neg]
  horizontal i j f := by
    have e := congrArg (fun v => v * T.δ f) (tangent_bracket one T H i j).1
    simp only [Finset.sum_mul,mul_assoc] at e
    simp only [Derivation.smul_apply,smul_eq_mul,Derivation.leibniz,mul_assoc]
    rw [← e]
    ring
  vertical i j := (tangent_bracket one T H i j).2

theorem tangent_readings (one : m = 1) (T : CurveTangent G)
    (H : ChartAction π χ D E B φ) : BracketReadings B φ (tangentFrame one T H) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro n hn i
  have w : cylinderWeight n = 1 := by
    change cylinderWeight (Fin.castAdd 2 (Fin.castAdd 6 (⟨n.val,hn⟩ : Fin 9))) = 1
    simp only [cylinderWeight,Fin.append_left]
  change φ (B n i) = A T.t i * T.δ (φ (X n)) + h i * φ (X n)
  simpa [eulerRows,w] using tangent_column one T n i

end Ericksen.AppendixJ
