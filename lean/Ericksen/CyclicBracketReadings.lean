import Ericksen.FrameGeometry
import Ericksen.ConstantSpectrum

namespace Ericksen.Plane
noncomputable section
open Frame Local

variable {M : Type*} [AddCommGroup M]

/-- Components of the three ordered brackets in the cyclic frame
(e₁,e₂,e₀), in the retained order 01,02,12. -/
def cycleBracketReadings (v : Fin 9 → M) : Fin 9 → M :=
  ![v 7,v 8,v 6,-v 1,-v 2,-v 0,-v 4,-v 5,-v 3]

/-- Cyclic changes of frame preserve the complete alternating bracket tensor,
including components where the two lower indices coincide. -/
theorem cycle_bracket_coeff (v : Fin 9 → M) (i j k : Fin 3) :
    coeff (cycleBracketReadings v) i j k =
      coeff v (Spectrum.nextIndex i) (Spectrum.nextIndex j) (Spectrum.nextIndex k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact neg_neg _

/-- Three cyclic changes return every bracket component with its original sign. -/
theorem cycle_brackets_three (v : Fin 9 → M) :
    cycleBracketReadings (cycleBracketReadings (cycleBracketReadings v)) = v := by
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

/-- Applying an additive map commutes with the signed change of bracket coordinates. -/
theorem map_cycle_brackets {N : Type*} [AddCommGroup N] (f : M →+ N) (v : Fin 9 → M) (j : Fin 9) :
    f (cycleBracketReadings v j)=cycleBracketReadings (f ∘ v) j := by
  fin_cases j <;> first | rfl | exact map_neg f _

/-- The three twist slots in the ordered-bracket convention rotate with two minus signs. -/
theorem cycle_bracket_twists (v : Fin 9 → M) :
    cycleBracketReadings v 2 = v 6 ∧ cycleBracketReadings v 4 = -v 2 ∧
      cycleBracketReadings v 6 = -v 4 := ⟨rfl,rfl,rfl⟩

/-- The two independent force covectors rotate into the second projector force
and the negative sum of the two original forces, respectively. -/
theorem cycle_bracket_forces (v : Fin 9 → M) (i : Fin 3) :
    force (cycleBracketReadings v) 0 i = force v 1 (Spectrum.nextIndex i) ∧
    force (cycleBracketReadings v) 1 i =
      -(force v 0 (Spectrum.nextIndex i) + force v 1 (Spectrum.nextIndex i)) := by
  fin_cases i <;> constructor
  · change -(v 8)-(-(v 0)) = v 0-v 8
    abel
  · change v 8 = -(-v 0+(v 0-v 8))
    abel
  · rfl
  · change v 7-(-v 3) = -(-v 3+(-v 7))
    abel
  · change -(-v 1) = v 1
    exact neg_neg _
  · change -(-v 5) = -((-v 1-v 5)+v 1)
    abel

/-- The zero-force condition is invariant in both directions for any real module. -/
theorem cycle_bracket_forces_zero_iff (v : Fin 9 → M) :
    (∀ a i,force (cycleBracketReadings v) a i=0) ↔ ∀ a i,force v a i=0 := by
  have next (i : Fin 3) : Spectrum.nextIndex (Spectrum.lastIndex i)=i := by fin_cases i <;> rfl
  constructor
  · intro h a i
    have k:=cycle_bracket_forces v (Spectrum.lastIndex i)
    rw [next] at k
    have one : force v 1 i=0 := k.1.symm.trans (h 0 _)
    have zero := k.2.symm.trans (h 1 _)
    rw [one,add_zero,neg_eq_zero] at zero
    fin_cases a <;> assumption
  · intro h a i
    fin_cases a
    · exact (cycle_bracket_forces v i).1.trans (h 1 _)
    · exact (cycle_bracket_forces v i).2.trans (by rw [h,h,zero_add,neg_zero])

variable [Module ℝ M]

/-- Koszul's connection coefficients transform with the same three labels
when the diagonal metric entries and bracket tensor are both relabeled. -/
theorem cycle_bracket_gamma (w : Vec 3) (v : Fin 9 → M) (i j k : Fin 3) :
    gamma (w ∘ Spectrum.nextIndex) (cycleBracketReadings v) i j k =
      gamma w v (Spectrum.nextIndex i) (Spectrum.nextIndex j) (Spectrum.nextIndex k) := by
  simp only [gamma,Function.comp_apply,cycle_bracket_coeff]

end
end Ericksen.Plane
