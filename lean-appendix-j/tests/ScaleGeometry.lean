import AppendixJ.ScaleComponent

open Ericksen.AppendixJ Matrix MvPolynomial

/-- Dimension zero is included. The top determinant is empty, so
the vertical line survives, even with a single chart. -/
example (S : ScaleAtlas ℂ Unit 0) (h : Fin 3 → ℂ)
    (rk : ScaleRanks S (0 : Matrix (Fin 0) (Fin 3) ℂ) h)
    (pos : 0 < (spatialRows (m := 0) 0 h).rank) :
    ∃ p : Fin 3 → ℂ, h ⬝ᵥ p = 1 := by
  have top : ScaleTop S := by
    intro b _
    exact ⟨fun _ => (),by simp⟩
  obtain ⟨p,_,e⟩ := scale_lift S _ h top rk pos
  exact ⟨p,e⟩

/-- A locally solvable transverse example. Its regular form must
evaluate to three on the horizontal direction. -/
example : ∃ b : Fin 1 → ℂ, (∀ i, b i ∈ (⊤ : Subring ℂ)) ∧
    ∀ v, b ⬝ᵥ ((!![1,0,0] : Matrix (Fin 1) (Fin 3) ℂ) *ᵥ v) = ![3,0,0] ⬝ᵥ v := by
  refine regular_partial_connection _ _ (by simp) (n := 1) (fun _ => 0) (fun _ => 0)
    (rank_le_card_height _ |>.trans (by simp)) ?_ ?_
  · constructor <;> simp [det_fin_one]
  · intro v z
    have hv := congrFun z 0
    simp [mulVec,dotProduct,Fin.sum_univ_three] at hv
    simp [dotProduct,Fin.sum_univ_three,hv]

/-- The pivot can omit slot zero. The order of the remaining slots
matters for the sign of the determinant. -/
example : (flagMatrix (![0,0,2] : Fin 3 → ℂ) ![0,3,1] 0).det = -6 := by
  norm_num [flagMatrix,det_fin_three,Pi.single_apply]
  change (2 : ℂ)*3*1 = 6
  norm_num

/-- Adjoining Euler to a transverse span increases its rank. -/
example : (withEuler (!![1,0,0;0,0,0] : Matrix (Fin 2) (Fin 3) ℂ) ![0,1]).rank ≠
    (!![1,0,0;0,0,0] : Matrix (Fin 2) (Fin 3) ℂ).rank := by
  rw [ne_eq,← euler_rank_test]
  rintro ⟨v,e⟩
  have n := congrFun e 1
  simp [mulVec,dotProduct,Fin.sum_univ_three] at n

/-- Opposite orientations of the second bracket pair. -/
example (y : Fin 17 → ℂ) :
    eval y (bracketRow X 2 0 1) = -y 4 ∧ eval y (bracketRow X 0 2 1) = y 4 := by
  simp [bracketRow]

/-- A determinant with one horizontal and two vertical coefficients
is unchanged by adding a multiple of the Killing triple. -/
example (t : ℂ) :
    (flagColumns (![1,0,0] : Fin 3 → ℂ) (![0,1,0] + t • (![0,0,1] : Fin 3 → ℂ)) ![0,0,1]).det = 1 := by
  simp [flagColumns,det_fin_three]
