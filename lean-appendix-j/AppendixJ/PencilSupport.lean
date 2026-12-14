import AppendixJ.PencilZeros
import AppendixJ.QuadBound
import AppendixJ.PencilProfiles

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 2600000
local notation "F" => Fin 7 → ℂ

variable {s u : ℝ} {a : ℂ}

def correctedWeights (s u a : ℂ) := weights (gap s u) (ratio s u) a

theorem last (c : Chart s u a) (w : Fin 214 → Fin 7 → ℂ) :
    ∃ q, LastThree s u a (correctedWeights s u a w) q := by
  obtain ⟨g,hg,eg⟩ := obtain51 w c
  obtain ⟨h,hh,eh⟩ := obtain55 w c
  obtain ⟨k,hk,ek⟩ := obtain178 w c
  refine ⟨fun i => if i = 51 then g else if i = 55 then h else k,⟨?_,eg,eh,ek⟩⟩
  intro i hi
  rcases hi with rfl|rfl|rfl
  · exact hg
  · exact hh
  · exact hk

/-- The leading forms come from the actual 214 equations. No input
on the quadratic coefficients or the degree-three graph is required. -/
theorem nine (c : Chart s u a) (w : Fin 214 → Fin 7 → ℂ) :
    ∃ q, Quadratics s u a (trim (correctedWeights s u a w)) q := by
  obtain ⟨_,h⟩ := last c w
  exact splice c (entries c) h


/-- A single family realizes the nine comparisons, the five squares
in the successive quotients, and the binary equation in both directions. -/
theorem independent_section (c : Chart s u a) (w : Fin 214 → Fin 7 → ℂ) :
    ∃ q, Quadratics s u a (trim (correctedWeights s u a w)) q ∧
    PowerWitness (listQ q) (independentReadings a ∘ Equiv.swap 1 4) (fun _ => 2) ∧
    ∀ y, (∀ g ∈ listQ q, eval y g = 0) ↔
      y = collisionPlane a (y 0) (y 6) ∧ eval y (pencil s u a) = 0 := by
  obtain ⟨q,h⟩ := nine c w
  exact ⟨q,h,powers c h.table,zeros_iff c h.table⟩

end
end Ericksen.AppendixJ.Pencil
