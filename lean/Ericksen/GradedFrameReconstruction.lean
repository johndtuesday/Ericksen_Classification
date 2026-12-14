import Ericksen.WeightedCircuitCalculus

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Frame Compatibility

/-- Integer weights on the nine brackets and six first-derivative slots. -/
def jetWeights : Fin 15 → ℤ := Fin.append (fun _ : Fin 9 => 1) (fun _ : Fin 6 => 2)

/-- The paper's positive state weights, viewed in the integer grading. -/
def stateWeights (i : Fin 17) : ℤ := Frame.weight i

/-- The nine frame bracket coordinates all have weight one. -/
abbrev bracketWeights := fun _ : Fin 9 => (1:ℤ)

private theorem grade_append {n m : ℕ} {α : Type*} (P : α → Prop)
    (a : Fin n → α) (b : Fin m → α) (ha : ∀ i,P (a i)) (hb : ∀ j,P (b j)) :
    ∀ s,P (Fin.append a b s) := by
  intro s
  induction s using Fin.addCases <;> simp_all

private theorem grade_order {α : Type*} (P : α → Prop) (d : Vec 3) (J : Fin 3 → α)
    (R : Vec 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) (A : Fin 2 → Fin 3 → Fin 3 → α)
    (hJ : ∀ l,P (J l)) (hR : ∀ w i j k l,P (R w i j k l)) (hA : ∀ a i j,P (A a i j)) :
    ∀ s,P (orderRows d J R A s) := by
  unfold orderRows
  dsimp only
  apply grade_append (n:=3) (m:=18) _ _ _ hJ
  apply grade_append (n:=6) (m:=12)
  · intro s; exact hR .. 
  apply grade_append (n:=6) (m:=6)
  · intro s; exact hR ..
  · intro s; exact hA ..

/-- Extracting an ordered signed bracket entry preserves the common degree. -/
theorem bracket_entry_grade {n : ℕ} {w : Fin n → ℤ} {p : Fin 9 → Poly n} {k : ℤ}
    (h : ∀ j,CircuitGrade w (p j) k) (i j l : Fin 3) : CircuitGrade w (coeff p i j l) k := by
  have neg (q : Fin 9) := (weightedHomogeneousSubmodule ℝ w k).neg_mem (h q)
  fin_cases i <;> fin_cases j <;> first | exact h _ | exact neg _ | exact isWeightedHomogeneous_zero ℝ _ _

private theorem grade_force {n : ℕ} {w : Fin n → ℤ} {p : Fin 9 → Poly n} {k : ℤ}
    (h : ∀ j,CircuitGrade w (p j) k) (a : Fin 2) (i : Fin 3) : CircuitGrade w (force p a i) k := by
  let M := weightedHomogeneousSubmodule ℝ w k
  fin_cases a <;> fin_cases i <;> first
    | exact h _
    | exact M.neg_mem (h _)
    | exact M.sub_mem (h _) (h _)
    | exact M.sub_mem (M.neg_mem (h _)) (h _)

/-- Every geometric right-hand side is quadratic in the nine bracket readings,
including both curvature tensors and both pressure curls. -/
theorem geometric_rhs_grade (d : Vec 3) (s : Fin 21) :
    CircuitGrade bracketWeights (geometricRhs d s) 2 := by
  let M := weightedHomogeneousSubmodule ℝ bracketWeights 1
  let Q := weightedHomogeneousSubmodule ℝ bracketWeights 2
  have x (i : Fin 9) : CircuitGrade bracketWeights (X i : Poly 9) 1 := isWeightedHomogeneous_X ..
  have b := bracket_entry_grade x
  have g (w : Vec 3) (i j k : Fin 3) : CircuitGrade bracketWeights (gamma w (X : Fin 9 → Poly 9) i j k) 1 :=
    M.smul_mem _ (M.add_mem (M.sub_mem (M.smul_mem _ (b ..)) (M.smul_mem _ (b ..))) (M.smul_mem _ (b ..)))
  apply grade_order (fun p => CircuitGrade bracketWeights p 2) d _ _ _ _ _ _ s
  · intro l; apply Q.neg_mem; apply Q.sum_mem
    intro i _; exact Q.add_mem (Q.add_mem ((b ..).mul (b ..)) ((b ..).mul (b ..))) ((b ..).mul (b ..))
  · intro w i j k l; apply Q.neg_mem; apply Q.sum_mem
    intro m _; exact Q.sub_mem (Q.sub_mem ((g ..).mul (g ..)) ((g ..).mul (g ..))) ((b ..).mul (g ..))
  · intro a i j; apply Q.sum_mem; intro m _; exact (b ..).mul (grade_force x a m)

private theorem embed_first (i : Fin 9) : jetWeights (into15 i)=bracketWeights i := by simp [jetWeights,into15,bracketWeights]
private theorem embed_jet (i : Fin 15) : stateWeights (into17 i)=jetWeights i := by
  induction i using @Fin.addCases 9 6 <;> simp [stateWeights,Frame.weight,jetWeights,into17]

/-- The reconstructed first entries have weight two. -/
theorem first_reconstruction_grade (d : Vec 3) (s : Fin 27) :
    CircuitGrade jetWeights (Ypoly d (geometricRhs d) s) 2 := by
  apply IsWeightedHomogeneous.add
  · exact circuit_grade_rename (circuit_grade_row _ (geometric_rhs_grade d)) _ embed_first
  · apply circuit_grade_row; intro i
    simpa [jetWeights,qIndex] using isWeightedHomogeneous_X (R:=ℝ) jetWeights (qIndex i)

/-- The bracket residual in the second reconstruction has weight three. -/
theorem bracket_reconstruction_grade (d : Vec 3) (s : Fin 27) :
    CircuitGrade jetWeights (Rpoly d (geometricRhs d) s) 3 := by
  let M := weightedHomogeneousSubmodule ℝ jetWeights 3
  have deriv (a : Fin 3) (b : Fin 27) := circuit_grade_push
    (circuit_grade_row (aRight d b) (geometric_rhs_grade d)) _ embed_first
    (fun k => Ypoly d (geometricRhs d) (idx a k)) (fun k => first_reconstruction_grade d _)
  apply M.sub_mem (M.sub_mem (deriv ..) (deriv ..))
  apply M.sum_mem; intro m _
  have x (k : Fin 9) : CircuitGrade jetWeights (X (into15 k) : Poly 15) 1 := by
    simpa [embed_first,bracketWeights] using isWeightedHomogeneous_X (R:=ℝ) jetWeights (into15 k)
  exact (x _).mul (first_reconstruction_grade d _)

/-- Reconstructed derivatives of the six first-derivative readings have weight three. -/
theorem second_reconstruction_grade (d : Vec 3) (s : Fin 18) :
    CircuitGrade stateWeights (Epoly d (geometricRhs d) s) 3 := by
  apply IsWeightedHomogeneous.add
  · exact circuit_grade_rename (circuit_grade_row _ (bracket_reconstruction_grade d)) _ embed_jet
  · apply circuit_grade_row; intro i
    simpa [stateWeights,Frame.weight,tIndex] using isWeightedHomogeneous_X (R:=ℝ) stateWeights (tIndex i)

/-- Every reconstructed derivative on the fifteen lower state slots raises their weight by one. -/
theorem lower_field_grade (d : Vec 3) (a : Fin 3) (i : Fin 15) :
    CircuitGrade stateWeights (lowField d (geometricRhs d) a i) (jetWeights i+1) := by
  induction i using @Fin.addCases 9 6 with
  | left j => simpa [lowField,jetWeights] using circuit_grade_rename (first_reconstruction_grade d (idx a j)) _ embed_jet
  | right j => simpa [lowField,jetWeights] using second_reconstruction_grade d (idx a j)

/-- The 99 third-stage right-hand sides all have weight four. -/
theorem third_reconstruction_grade (d : Vec 3) (s : Fin 99) :
    CircuitGrade stateWeights (Kpoly d (geometricRhs d) s) 4 := by
  unfold Kpoly
  apply grade_append (n:=81) (m:=18) (fun p => CircuitGrade stateWeights p 4) _ _ _ _ s
  · intro k; exact circuit_grade_push (bracket_reconstruction_grade d _) _ embed_jet _ (lower_field_grade d _)
  · intro k; apply IsWeightedHomogeneous.sum; intro m _
    have x (j : Fin 9) : CircuitGrade stateWeights (X (into17 (into15 j)) : Poly 17) 1 := by
      simpa [embed_jet,embed_first,bracketWeights] using isWeightedHomogeneous_X (R:=ℝ) stateWeights (into17 (into15 j))
    exact (x _).mul (second_reconstruction_grade d _)

/-- Each entry of the specified 17-slot determining circuit has weight one above its output slot. -/
theorem determining_circuit_grade (d : Vec 3) (a : Fin 3) (j : Fin 17) :
    CircuitGrade stateWeights (circuit d (geometricRhs d) a j) (stateWeights j+1) := by
  induction j using @Fin.addCases 15 2 with
  | left k => simp only [circuit,Fin.append_left]; exact (embed_jet k).symm ▸ lower_field_grade d a k
  | right k => simpa [circuit,stateWeights,Frame.weight,thirdSolve] using
      circuit_grade_row (hRight (ratio d) (idx a (tSlot k))) (third_reconstruction_grade d)

end
end Ericksen.Plane
