import Ericksen.GradedFrameReconstruction

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Frame Compatibility

/-- The three selected lower residuals, the 45 unused third-stage rows and
all commutator defects used by the original Appendix G definition. -/
def paperSeeds (d : Vec 3) : Set (Poly 17) :=
  let r := geometricRhs d
  (Set.range (fun j => lowerDebt d r (retainedLower j)) ∪
    Set.range (fun j => thirdDebt d r (thirdComplement j))) ∪
      {p | ∃ i j k,p=defect (circuit d r) bracketPoly i j k}

private theorem second_rows_grade {n : ℕ} {w : Fin n → ℤ} {k : ℤ} (ρ : ℝ) (E : Fin 18 → Poly n)
    (h : ∀ j,CircuitGrade w (E j) k) (s : Fin 27) : CircuitGrade w (secondRows ρ E s) k :=
  (weightedHomogeneousSubmodule ℝ w k).sub_mem
    (circuit_grade_row _ (fun _ => h _)) (circuit_grade_row _ (fun _ => h _))

private theorem third_rows_grade {n : ℕ} {w : Fin n → ℤ} {k : ℤ} (ρ : ℝ) (E : Fin 54 → Poly n)
    (h : ∀ j,CircuitGrade w (E j) k) (s : Fin 99) : CircuitGrade w (thirdRows ρ E s) k := by
  induction s using @Fin.addCases 81 18 with
  | left j => exact (by simp only [thirdRows,Fin.append_left]; apply second_rows_grade; exact fun _ => h _)
  | right j => simp only [thirdRows,Fin.append_right]; exact (weightedHomogeneousSubmodule ℝ w k).sub_mem (h _) (h _)

/-- All 27 lower residuals, including the three retained by the manuscript, have weight three. -/
theorem lower_debt_grade (d : Vec 3) (s : Fin 27) : CircuitGrade stateWeights (lowerDebt d (geometricRhs d) s) 3 := by
  apply circuit_grade_rename ((weightedHomogeneousSubmodule ℝ jetWeights 3).sub_mem (bracket_reconstruction_grade d s)
    (second_rows_grade _ _ (fun _ => circuit_grade_row _ (bracket_reconstruction_grade d)) _))
  intro i
  induction i using @Fin.addCases 9 6 <;> simp [into17,stateWeights,Frame.weight,jetWeights]

/-- All 99 third-stage residuals, including the 45 complementary rows, have weight four. -/
theorem third_debt_grade (d : Vec 3) (s : Fin 99) : CircuitGrade stateWeights (thirdDebt d (geometricRhs d) s) 4 :=
  (weightedHomogeneousSubmodule ℝ stateWeights 4).sub_mem (third_reconstruction_grade d s)
    (third_rows_grade _ _ (fun _ => circuit_grade_row _ (third_reconstruction_grade d)) _)

/-- The bracket coefficient multiplying a determining column has weight one. -/
theorem bracket_polynomial_grade (i j k : Fin 3) : CircuitGrade stateWeights (bracketPoly i j k) 1 := by
  have init : CircuitGrade bracketWeights (Frame.coeff (X : Fin 9 → Poly 9) i j k) 1 :=
    bracket_entry_grade (fun i => isWeightedHomogeneous_X (R:=ℝ) bracketWeights i) i j k
  apply circuit_grade_rename (circuit_grade_rename init into15 (u:=jetWeights) _) into17
  · intro s; induction s using @Fin.addCases 9 6 <;> simp [stateWeights,Frame.weight,jetWeights,into17]
  · intro s; simp [bracketWeights,jetWeights,into15]

/-- The commutator residual in slot j has degree two above that slot. -/
theorem commutator_defect_grade (d : Vec 3) (i k : Fin 3) (j : Fin 17) :
    CircuitGrade stateWeights (defect (circuit d (geometricRhs d)) bracketPoly i k j) (stateWeights j+2) := by
  let M := weightedHomogeneousSubmodule ℝ stateWeights (stateWeights j+2)
  have dir (a b : Fin 3) : CircuitGrade stateWeights (act (circuit d (geometricRhs d)) a
      (circuit d (geometricRhs d) b j)) (stateWeights j+2) := by
    rw [circuit_act_push]
    exact circuit_grade_push (determining_circuit_grade d b j) id (fun _ => rfl) _ (determining_circuit_grade d a)
  apply M.sub_mem (M.sub_mem (dir i k) (dir k i))
  apply M.sum_mem; intro a _
  have eq : (1:ℤ)+(stateWeights j+1)=stateWeights j+2 := by omega
  have h := (bracket_polynomial_grade i k a).mul (determining_circuit_grade d a j)
  rw [eq] at h; exact h

/-- Every seed of the exact paper ideal lies in degree three, four or five. -/
theorem paper_seed_grade (d : Vec 3) {p : Poly 17} (hp : p∈paperSeeds d) :
    ∃ k : ℕ,3≤k ∧ k≤5 ∧ CircuitGrade stateWeights p (k:ℤ) := by
  rcases hp with ((⟨j,rfl⟩|⟨j,rfl⟩)|⟨i,j,q,rfl⟩)
  · exact ⟨3,by decide,by decide,lower_debt_grade d _⟩
  · exact ⟨4,by decide,by decide,third_debt_grade d _⟩
  · refine ⟨Frame.weight q+2,?_,?_,?_⟩
    · fin_cases q <;> decide
    · fin_cases q <;> decide
    · simpa [stateWeights] using commutator_defect_grade d i j q

/-- Each differentiated generator has its seed degree plus the word length. -/
theorem paper_word_grade (d : Vec 3) {p : Poly 17} (hp : p∈paperSeeds d) (s : List (Fin 3)) :
    ∃ k : ℕ,3≤k ∧ k≤5 ∧ CircuitGrade stateWeights (word (circuit d (geometricRhs d)) s p) ((k+s.length:ℕ):ℤ) := by
  obtain ⟨k,lo,hi,h⟩ := paper_seed_grade d hp
  exact ⟨k,lo,hi,by simpa using circuit_grade_word (determining_circuit_grade d) h s⟩

end
end Ericksen.Plane
