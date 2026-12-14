import AppendixJ.SweepAngles
import AppendixJ.SweepRelative
import AppendixJ.ThirdOrdinary

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Jet
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ} {I : Ideal P}
    (spec : Angle.Simple s u) (inc : finiteIdeal (ascending s u) ≤ I)
include spec inc
attribute [local instance] RingHom.ker_isPrime

theorem point_bound (nz : a ≠ 0) (ok : ¬rankLoss s u (a^2))
    (hit : cylinderPoint a ∈ zeroLocus I) (outside : ∃ b, cylinderPoint b ∉ zeroLocus I) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))) ≤ 3 :=
  section_closed_point_bound I a hit (layout a) outside
    ((ordinary ((chart_iff spec nz).mpr ok)).rows inc hit)

variable [I.IsPrime]

/-- An oversized component cannot contain the whole line by J.5.
The relative section now handles every ordinary contact. -/
theorem component_bound (nz : a ≠ 0) (ok : ¬rankLoss s u (a^2))
    (hit : cylinderPoint a ∈ zeroLocus I) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  exact (not_le_of_gt large) (section_component_bound I a hit (layout a)
    (Third.separation spec inc large) ((ordinary ((chart_iff spec nz).mpr ok)).rows inc hit))

theorem contact (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (nz : a ≠ 0)
    (hit : cylinderPoint a ∈ zeroLocus I) : rankLoss s u (a^2) := by
  by_contra h
  exact (not_le_of_gt large) (component_bound spec inc nz h hit)

theorem at_most_two :
    ∃ S : Finset ℂ, S.card ≤ 2 ∧ ∀ a : ℂ, a ≠ 0 →
      cylinderPoint a ∈ zeroLocus I → 3 < Algebra.trdeg ℂ (P ⧸ I) → a^2 ∈ S := by
  classical
  refine ⟨{-Third.rankValue s u,Third.rankValue s u},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro t nt hit large
    simpa only [Finset.mem_insert,Finset.mem_singleton] using contact spec inc large nt hit

theorem progression_contact (prog : s = u^2) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    (nz : a ≠ 0) (hit : cylinderPoint a ∈ zeroLocus I) :
    (u : ℂ)*a^2 = -1 ∨ (u : ℂ)*a^2 = 1 := by
  have h := contact spec inc large nz hit
  rw [rankLoss,Third.progression_value spec (by exact_mod_cast prog)] at h
  rcases h with e|e <;> simp [e,spec.u0]

end
end Ericksen.AppendixJ.Sweep
