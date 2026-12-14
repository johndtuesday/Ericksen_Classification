import CoframeGeometry
import AppendixJ.RealProlongation
import Ericksen.GradedCompatibilitySeeds
import Ericksen.WeightedPolynomialEvaluation

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Plane Local
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (d : Vec 3)
local notation "F" => circuit d (geometricRhs d)

theorem circuit_real_word (w : List (Fin 3)) (p : Poly 17) :
    realWord F w p = word F w p := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [realWord,word,ih]; rfl

/-- Compare the *actual* ideal, including all word lengths, to the
separate project's real presentation. -/
theorem paper_real_ideal : paperIdeal d = realWordIdeal F (paperSeeds d) := by
  change reducedIdeal F (paperSeeds d) = _
  unfold reducedIdeal realWordIdeal
  simp only [circuit_real_word]

theorem circuit_columns_eq : circuitColumns d = complexColumns F := rfl

theorem grade_natural {p : Poly 17} {k : ℕ}
    (h : CircuitGrade stateWeights p (k : ℤ)) :
    IsWeightedHomogeneous cylinderWeight p k := by
  intro m hm
  have e := h hm
  change Finsupp.weight (fun j => (Frame.weight j : ℤ)) m = _ at e
  rw [circuit_weight_int_cast] at e
  exact Int.ofNat_inj.mp e

theorem circuit_column_weights (i j) :
    IsWeightedHomogeneous cylinderWeight (F i j) (cylinderWeight j + 1) := by
  apply grade_natural
  rw [Nat.cast_add,Nat.cast_one]
  exact determining_circuit_grade d i j

theorem circuit_seed_weights (p : Poly 17) (hp : p ∈ paperSeeds d) :
    ∃ n, IsWeightedHomogeneous cylinderWeight p n := by
  obtain ⟨n,_,_,e⟩ := paper_seed_grade d hp
  exact ⟨n,grade_natural e⟩

theorem circuit_seed_defect (i j n) : realDefect F bracketPoly i j n ∈ paperSeeds d :=
  Or.inr ⟨i,j,n,rfl⟩

theorem circuit_preserves : PreservesEquations (stateDeriv (circuitColumns d)) (paperIdeal d) := by
  rw [circuit_columns_eq,paper_real_ideal]
  exact realWordIdeal_stable _ _ (circuit_column_weights d) (circuit_seed_weights d)

theorem circuit_commutes : BracketEquations (paperIdeal d) (circuitColumns d) := by
  rw [circuit_columns_eq,paper_real_ideal]
  exact realWordIdeal_brackets _ _ bracketPoly circuit_bracket (circuit_seed_defect d)

/-- This is the conclusion of exists_bracket_pivot in ClassificationTarget.
The small build does not import the full bracket projection proof. -/
def PaperPivot : Prop :=
  ∀ x ∈ zeroLocus (paperIdeal d), x ≠ 0 → ∃ j : Fin 9, x (into17 (into15 j)) ≠ 0

theorem circuit_cover (pivot : PaperPivot d) : BracketCover (paperIdeal d) := by
  intro x hx nx
  obtain ⟨j,nz⟩ := pivot x hx nx
  exact ⟨into17 (into15 j),by fin_cases j <;> rfl,nz⟩

theorem circuit_data (pivot : PaperPivot d) : InvariantData (paperIdeal d) (circuitColumns d) := by
  rw [circuit_columns_eq,paper_real_ideal]
  apply realWordIdeal_data _ _ bracketPoly (circuit_column_weights d) (circuit_seed_weights d)
    circuit_bracket (circuit_seed_defect d)
  rw [← paper_real_ideal]
  exact circuit_cover d pivot

end Ericksen.AppendixJ.Integration
