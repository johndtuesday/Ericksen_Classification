import AppendixJ.LabelOrbit

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1450000
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} (M : ComponentFields I B)

def componentBrackets (I : Ideal P) (k : Fin 9) : P ⧸ I :=
  Ideal.Quotient.mkₐ ℂ I (X (Fin.castAdd 2 (Fin.castAdd 6 k)))

/-- The interface to the original circuit consists of the sparse
first expansion and the eight pivot readings. No transformed row
or change-of-label assumption occurs here. -/
structure CircuitReadings (M : ComponentFields I B) (d : Fin 3 → ℂ) : Prop where
  first : ∀ i j, M.D i (componentBrackets I j) =
    labelJet d (componentBrackets I) (readSix M.D (componentBrackets I)) i j
  six : ∀ j, readSix M.D (componentBrackets I) j =
    Ideal.Quotient.mkₐ ℂ I (X (Fin.castAdd 2 (Fin.natAdd 9 j)))
  last : ∀ j : Fin 2, M.D 2 (readSix M.D (componentBrackets I) (![0,4] j)) =
    Ideal.Quotient.mkₐ ℂ I (X (Fin.natAdd 15 j))

variable {d : Fin 3 → ℂ} (sp : SimpleRuler (d 0) (d 1) (d 2)) (C : CircuitReadings M d)

theorem component_bracket_row (I : Ideal P) (i j k) :
    Ideal.Quotient.mkₐ ℂ I (bracketRow X i j k) =
      labelCoeff (componentBrackets I) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    rfl

def ComponentFields.frame : LabelFrame (P ⧸ I) where
  d := d
  simple := sp
  D := M.D
  b := componentBrackets I
  first := C.first
  bracket := by
    intro i j f
    rw [← Derivation.commutator_apply,M.br]
    simp only [component_bracket_row]

theorem ComponentFields.frame_slots (k) :
    (M.frame sp C).slots k = Ideal.Quotient.mkₐ ℂ I (X k) := by
  induction k using @Fin.addCases 15 2
  · rename_i j
    induction j using @Fin.addCases 9 6
    · simp only [LabelFrame.slots,Fin.append_left,frame,componentBrackets]
    · rename_i n
      simp only [LabelFrame.slots,Fin.append_left,Fin.append_right]
      exact C.six n
  · rename_i j
    fin_cases j
    · exact C.last 0
    · exact C.last 1

theorem ComponentFields.frame_full : (M.frame sp C).full := by
  have e : (M.frame sp C).read = Ideal.Quotient.mkₐ ℂ I := by
    ext k
    exact (aeval_X _ _).trans (M.frame_slots sp C k)
  rw [LabelFrame.full,e]
  exact Ideal.Quotient.mkₐ_surjective ℂ I

def bracketHead (x : Fin 17 → ℂ) (j : Fin 9) := x (Fin.castAdd 2 (Fin.castAdd 6 j))

theorem ComponentFields.frame_orbit (L : PolynomialFamily Z B) (sub : I ≤ Z)
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) {r : Fin 3 → ℂ}
    (rates : ∀ i, (B.map (eval x)).col i = r i • jetEuler x) :
    (M.frame sp C).orbit (bracketHead x) r := by
  have hit := orbitPolynomial_hit x L.graded hx
  let χ := Ideal.Quotient.liftₐ I (orbitPolynomial x) (fun _ h => hit (sub h))
  have comp : ∀ f, χ (Ideal.Quotient.mkₐ ℂ I f) = orbitPolynomial x f := fun _ => rfl
  refine ⟨χ,?_,fun i => M.orbit_spatial χ comp L.weights i (rates i)⟩
  intro j
  change orbitPolynomial x (X (Fin.castAdd 2 (Fin.castAdd 6 j))) = _
  rw [orbitPolynomial_X]
  simp only [cylinderWeight,Fin.append_left,pow_one,bracketHead,frame]

end
end Ericksen.AppendixJ
