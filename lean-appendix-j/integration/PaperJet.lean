import PaperRows
import ClassificationTarget
import AppendixJ.JetTangent

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)

/-- Apply G.S1 on the classification ring, with the prescribed ordering. -/
theorem paper_coverage (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) :
    PaperPivot d :=
  fun _ => exists_bracket_pivot (ordered_simple pos lo hi)

variable {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I))

noncomputable def orderedFrame (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    (q : I ∈ (paperIdeal d).minimalPrimes) (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :=
  paperRowFrame pos lo hi (paper_coverage pos lo hi) q large

theorem ordered_frame_full : (orderedFrame pos lo hi q large).full :=
  paper_row_full pos lo hi (paper_coverage pos lo hi) q large

theorem ascending_frame :
    ((orderedFrame pos lo hi q large).change true).d = Jet.ascending (d 2 / d 1) (d 0 / d 1) := by
  funext i
  fin_cases i <;> rfl

/-- The same 56 polynomials are available in every algebra of readings.
The spectrum in these polynomials is the one in the chosen chart. -/
theorem chart_equations (G : LabelFrame (P ⧸ I)) (i : Fin 56) :
    Jet.rows G.d i ∈ G.relations := Jet.necessary G i

variable (ids : Jet.identities (d 2 / d 1) (d 0 / d 1))
include ids

theorem ordered_center :
    Nonempty (OrderedMinor ((orderedFrame pos lo hi q large).change true)
      (d 2 / d 1) (d 0 / d 1)) := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact Jet.ordered _ (ascending_frame pos lo hi q large) b c a (Jet.select_center a ids)

include pos lo hi q large in
/-- Incidence is independent of every local calculation on a cylinder. -/
theorem incidence_of_identities :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x ((circuitColumns d).map (eval x)) := by
  obtain ⟨T⟩ := ordered_center pos lo hi q large ids
  exact paper_row_incidence pos lo hi (paper_coverage pos lo hi) q large T

def PaperCylinderTests (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) : Prop :=
  ∀ I : Ideal P, ∀ q : I ∈ (paperIdeal d).minimalPrimes,
    ∀ large : 3 < Algebra.trdeg ℂ (P ⧸ I), (orderedFrame pos lo hi q large).localRows

theorem dimension_of_identities (tests : PaperCylinderTests pos lo hi) : DimensionBound d := by
  apply paper_dimension_from_rows pos lo hi (paper_coverage pos lo hi)
  intro J qJ big
  exact ⟨ordered_center pos lo hi qJ big ids,tests J qJ big⟩

omit ids in
/-- The ordered input to the classification, with G.S1 and row
necessity supplied internally. Only arithmetic and local tests remain. -/
theorem ordered_dimension_of_identities
    (det : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Jet.identities s u)
    (localTests : ∀ d : Vec 3, ∀ pos : ∀ i, 0 < d i, ∀ lo : d 2 < d 1, ∀ hi : d 1 < d 0,
      (∏ i, d i) = 1 → PaperCylinderTests pos lo hi) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d := by
  intro e p l h vol
  obtain ⟨u,s,t⟩ := ordered_ruler p l h
  exact dimension_of_identities p l h (det _ _ s t u) (localTests e p l h vol)

end Ericksen.AppendixJ.Integration
