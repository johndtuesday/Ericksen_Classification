import AppendixJ.SectionLayouts
import AppendixJ.SectionApproximation
import AppendixJ.CollisionQuartics

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The ordinary measurements, postponing z₉ until the pencil is available.
The section and the two linear combinations have not changed. -/
def order : Fin 6 → Fin 6 := ![0,2,3,4,1,5]

theorem permutation : Function.Bijective order :=
  ⟨by unfold Function.Injective; decide,by unfold Function.Surjective; decide⟩

def layout (a : ℂ) : NormalSection 7 6 :=
  ⟨(ordinarySection a).slots, ordinaryReadings a ∘ order, fun _ => 2, by
    intro v hv
    apply ordinaryReadings_separate a v
    intro i
    obtain ⟨j,rfl⟩ := permutation.2 i
    exact hv j⟩

/-- The restriction z₂ = 0 in the seven free variables, followed by
identification with the free coordinates of J.7.2. -/
def restrictToSix : Fin 7 → Poly 6 := ![0,X 2,X 4,X 1,X 3,X 0,X 5]

theorem linear_restriction (i : Fin 7) : (restrictToSix i).IsHomogeneous 1 := by
  fin_cases i
  · exact isHomogeneous_zero _ ℂ _
  all_goals exact isHomogeneous_X ℂ _

theorem quadratic {q : Poly 7} (h : q.IsHomogeneous 2) :
    (bind₁ restrictToSix q).IsHomogeneous 2 := by
  rw [← aeval_eq_bind₁]
  exact h.aeval restrictToSix linear_restriction

end
end Ericksen.AppendixJ.Sweep
