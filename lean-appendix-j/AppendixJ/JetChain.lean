import AppendixJ.FrameMinorIdeal
import AppendixJ.LabelRegular

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {n : ℕ}

/-- A directional derivative evaluated in a complex algebra. This
form permits differentiation before passing to a frame quotient. -/
def diff (x y : Fin n → A) (p : MvPolynomial (Fin n) ℂ) :=
  ∑ i, aeval x (pderiv i p) * y i

theorem eval_map (L : A →ₐ[ℂ] B) (x : Fin n → A) (p : MvPolynomial (Fin n) ℂ) :
    L (aeval x p) = aeval (L ∘ x) p := by
  have h : L.comp (aeval x) = aeval (L ∘ x) := by ext; simp
  exact DFunLike.congr_fun h p

theorem diff_map (L : A →ₐ[ℂ] B) (x y : Fin n → A) (p : MvPolynomial (Fin n) ℂ) :
    L (diff x y p) = diff (L ∘ x) (L ∘ y) p := by
  simp only [diff,map_sum,map_mul,eval_map,Function.comp_apply]

theorem diff_chain (D : Derivation ℂ A A) (x : Fin n → A) (p : MvPolynomial (Fin n) ℂ) :
    diff x (D ∘ x) p = D (aeval x p) := by
  rw [quotient_polynomial_chain (aeval x) D p]
  simp only [diff,aeval_X,Function.comp_apply]

theorem map_join {M N : Type} {m n : ℕ} (f : M → N) (x : Fin m → M) (y : Fin n → M) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext i
  induction i using Fin.addCases <;> simp

theorem map_part (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (x : Fin 9 → A) (k : Fin 27) :
    L (labelPart d x k) = labelPart d (L ∘ x) k := by
  fin_cases k <;> simp [labelPart]

theorem eval_part (d : Fin 3 → ℂ) (b : Fin 9 → A) (k : Fin 27) :
    aeval b (labelPart d (X : Fin 9 → MvPolynomial (Fin 9) ℂ) k) = labelPart d b k := by
  rw [map_part,show aeval b ∘ (X : Fin 9 → MvPolynomial (Fin 9) ℂ) = b by ext; simp]

theorem map_jet (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (i k) :
    L (labelJet d b q i k) = labelJet d (L ∘ b) (L ∘ q) i k := by
  rw [labelJet,labelJet,map_add,map_part]
  exact congrArg (_ + ·) (labelSymbol_linear L.toLinearMap _ _ _)

theorem map_coeff (L : A →ₐ[ℂ] B) (b : Fin 9 → A) (i j k : Fin 3) :
    L (labelCoeff b i j k) = labelCoeff (L ∘ b) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [labelCoeff]

end
end Ericksen.AppendixJ.Jet
