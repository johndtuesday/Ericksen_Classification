import AppendixJ.CoframeReconstruction
import AppendixJ.PunctureCharacters

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1600000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} {s u : ℂ}
  (M : ComponentFields I B) (prime : I.IsPrime) (meets : HasPuncture I)
  (co : ∀ x ∈ zeroLocus I, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
include prime meets co

theorem ComponentFields.readings_six (j : Fin 6) :
    readSix M.D (componentBrackets I) j = Ideal.Quotient.mkₐ ℂ I (X (Fin.castAdd 2 (Fin.natAdd 9 j))) := by
  apply meets.separates prime
  intro x hx nx χ ev
  rw [ev,eval_X]
  exact (congrFun (M.six_value χ ev) j).trans ((co x hx nx).selected_six j)

theorem ComponentFields.readings_last (j : Fin 2) :
    M.D 2 (readSix M.D (componentBrackets I) (![0,4] j)) = Ideal.Quotient.mkₐ ℂ I (X (Fin.natAdd 15 j)) := by
  rw [M.readings_six prime meets co]
  apply meets.separates prime
  intro x hx nx χ ev
  rw [M.derivative_value χ ev,ev,eval_X]
  exact (co x hx nx).selected_last j

theorem ComponentFields.readings_first (sp : SimpleRuler s 1 u) (i j) :
    M.D i (componentBrackets I j) =
      labelJet ![s,1,u] (componentBrackets I) (readSix M.D (componentBrackets I)) i j := by
  apply meets.separates prime
  intro x hx nx χ ev
  have rows := co x hx nx
  have six : χ ∘ readSix M.D (componentBrackets I) = frameSix x :=
    (M.six_value χ ev).trans (funext rows.selected_six)
  rw [labelJet_character,ComponentFields.bracket_value χ ev,six]
  exact (M.derivative_value χ ev i (Fin.castAdd 2 (Fin.castAdd 6 j))).trans (rows.reconstruct sp i j)

/-- No auxiliary first-jet expansion is required on the component. -/
theorem ComponentFields.from_coframe (sp : SimpleRuler s 1 u) :
    CircuitReadings M ![s,1,u] :=
  ⟨M.readings_first prime meets co sp,M.readings_six prime meets co,M.readings_last prime meets co⟩

end Ericksen.AppendixJ
