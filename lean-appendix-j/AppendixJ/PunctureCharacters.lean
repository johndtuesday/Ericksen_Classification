import AppendixJ.MinimalOrbit
import AppendixJ.ComponentLabels

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 390000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

/-- It suffices to test the puncture. Multiply the difference by a
coordinate which survives at some point and then cancel in the domain. -/
theorem HasPuncture.separates (h : HasPuncture I) (prime : I.IsPrime)
    (f g : P ⧸ I) (equal : ∀ x ∈ zeroLocus I, x ≠ 0 → ∀ χ : (P ⧸ I) →ₐ[ℂ] ℂ,
      (∀ p, χ (Ideal.Quotient.mkₐ ℂ I p) = eval x p) → χ f = χ g) : f = g := by
  obtain ⟨y,hy,ny⟩ := h
  obtain ⟨i,ne⟩ : ∃ i, y i ≠ 0 := by
    by_contra! van
    exact ny (funext van)
  have xi : X i ∉ I := fun mem => ne (by simpa using hy (X i) mem)
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I f
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I g
  have prod : X i * (p-q) ∈ I := by
    rw [← prime.radical,← vanishingIdeal_zeroLocus_eq_radical]
    intro x hx
    by_cases nx : x = 0
    · simp [nx]
    obtain ⟨χ,ev⟩ := chart_evaluation I x hx
    rw [map_mul,map_sub,← ev p,← ev q,equal x hx nx χ ev,sub_self,mul_zero]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((prime.mem_or_mem prod).resolve_left xi)

variable (M : ComponentFields I B) {x : Fin 17 → ℂ} (χ : (P ⧸ I) →ₐ[ℂ] ℂ)
    (ev : ∀ p, χ (Ideal.Quotient.mkₐ ℂ I p) = eval x p)
include ev

theorem ComponentFields.derivative_value (i j) :
    χ (M.D i (Ideal.Quotient.mkₐ ℂ I (X j))) = B.map (eval x) j i := by
  have e := congrArg (fun A : Matrix (Fin 17) (Fin 3) (P ⧸ I) => A j i) M.columns
  exact (congrArg χ e).trans (ev (B j i))

theorem ComponentFields.bracket_value : χ ∘ componentBrackets I = bracketHead x := by
  funext j
  change χ (Ideal.Quotient.mkₐ ℂ I (X (Fin.castAdd 2 (Fin.castAdd 6 j)))) = _
  rw [ev,eval_X]
  rfl

theorem ComponentFields.six_value :
    χ ∘ readSix M.D (componentBrackets I) =
      selectSix (fun i j => B.map (eval x) (Fin.castAdd 2 (Fin.castAdd 6 j)) i) := by
  funext j
  fin_cases j
  · exact M.derivative_value χ ev 1 1
  · exact M.derivative_value χ ev 2 0
  · exact M.derivative_value χ ev 2 1
  · exact M.derivative_value χ ev 2 5
  · exact M.derivative_value χ ev 2 6
  · exact M.derivative_value χ ev 2 8

end Ericksen.AppendixJ
