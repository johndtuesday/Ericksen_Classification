import Ericksen.CyclicStateJets

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- At each q pivot the determining circuit returns the corresponding stored
q coordinate as a polynomial identity for every choice of right-hand sides. -/
theorem bracket_pivot_polynomial (d : V) (r : Fin 21 → Poly 9) (a : Fin 6) :
    let ij:=unpack (m:=3) (n:=9) (qSlot a)
    circuit d r ij.1 (into17 (into15 ij.2)) = X (into17 (qIndex a)) := by
  dsimp only
  simp only [circuit,into17,Fin.append_left,lowField,into15,idx_unpack,Ypoly]
  fin_cases a <;> simp +decide [qSlot,firstPart,aRight,nRow,row,into17]

/-- At either tau pivot the first derivative of the selected q is exactly
the corresponding stored tau, again before restriction to compatibility. -/
theorem second_pivot_polynomial (d : V) (r : Fin 21 → Poly 9) (a : Fin 2) :
    let ij:=unpack (m:=3) (n:=6) (tSlot a)
    circuit d r ij.1 (into17 (qIndex ij.2)) = X (tIndex a) := by
  dsimp only
  simp only [circuit,into17,Fin.append_left,lowField,qIndex,Fin.append_right,idx_unpack,Epoly]
  fin_cases a <;> simp +decide [tSlot,tRight,zRow,row]

/-- One coordinate equation for the cyclic state in the original coordinate ring. -/
def cyclicCoordinateLaw (d : V) (i : Fin 3) (k : Fin 17) : Prop :=
  paperFrameDerivative d (Spectrum.nextIndex i) (cycleQuotientState d k) =
    aeval (cycleQuotientState d) (MvPolynomial.map Complex.ofRealHom
      (circuit (d ∘ Spectrum.nextIndex) (geometricRhs (d ∘ Spectrum.nextIndex)) i k))

/-- Exactly the eight direction-coordinate pairs used to define the new free jet readings. -/
def cyclicPivotEntry (i : Fin 3) (k : Fin 17) : Prop :=
  (∃ a : Fin 6, i=(unpack (m:=3) (n:=9) (qSlot a)).1 ∧
      k=into17 (into15 (unpack (m:=3) (n:=9) (qSlot a)).2)) ∨
  (∃ a : Fin 2, i=(unpack (m:=3) (n:=6) (tSlot a)).1 ∧
      k=into17 (qIndex (unpack (m:=3) (n:=6) (tSlot a)).2))

private instance pivotDecision (i : Fin 3) (k : Fin 17) : Decidable (cyclicPivotEntry i k) := by
  unfold cyclicPivotEntry
  infer_instance

/-- All eight pivot coordinate equations hold identically in the cyclic
quotient state. This uses neither spectrum simplicity nor a nonzero twist. -/
theorem cyclic_pivot_law (d : V) {i : Fin 3} {k : Fin 17} (h : cyclicPivotEntry i k) :
    cyclicCoordinateLaw d i k := by
  obtain ⟨br,q,t⟩:=cycle_state_blocks (fun i=>paperFrameDerivative d i) (quotientBracketReadings d)
  rcases h with ⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
  · unfold cyclicCoordinateLaw
    rw [bracket_pivot_polynomial,map_X,aeval_X]
    change paperFrameDerivative _ _ (cycleStateJets _ _ _)=cycleStateJets _ _ _
    rw [br,q]
    rfl
  · unfold cyclicCoordinateLaw
    rw [second_pivot_polynomial,map_X,aeval_X]
    change paperFrameDerivative _ _ (cycleStateJets _ _ _)=cycleStateJets _ _ _
    rw [q,t]
    rfl

/-- The nonpivot part has 43 entries among the 51 spatial coordinate equations. -/
theorem cyclic_nonpivot_count :
    (Finset.univ.filter (fun p : Fin 3 × Fin 17 => ¬cyclicPivotEntry p.1 p.2)).card=43 := by decide

end
end Ericksen.Plane
