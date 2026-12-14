import AppendixJ.PlusRoot
import AppendixJ.SweepContact

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Jet
variable {s u : ℝ} {a : ℂ} {I : Ideal P}
    (spec : Angle.Simple s u) (inc : finiteIdeal (ascending s u) ≤ I)
include spec

/-- No pole restriction and no choice of a preferred planar chart. -/
theorem at_positive (e : a^2 = -Third.rankValue s u) (off : s ≠ u^2) :
    Relative s u a positive := by
  obtain ⟨d,g⟩ := positive_root spec e
  exact relative d g (by exact_mod_cast off)

include inc
attribute [local instance] RingHom.ker_isPrime

theorem local_bound (e : a^2 = -Third.rankValue s u) (off : s ≠ u^2)
    (hit : cylinderPoint a ∈ zeroLocus I) (outside : ∃ b, cylinderPoint b ∉ zeroLocus I) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))) ≤ 3 :=
  section_closed_point_bound I a hit positive outside ((at_positive spec e off).rows inc hit)

variable [I.IsPrime]

theorem prime_bound (e : a^2 = -Third.rankValue s u) (off : s ≠ u^2)
    (hit : cylinderPoint a ∈ zeroLocus I) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  exact (not_le_of_gt large) (section_component_bound I a hit positive
    (Third.separation spec inc large) ((at_positive spec e off).rows inc hit))

theorem collision_only (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    (hit : cylinderPoint a ∈ zeroLocus I) (e : a^2 = -Third.rankValue s u) : s = u^2 := by
  by_contra off
  exact (not_le_of_gt large) (prime_bound spec inc e off hit)

theorem reduced_contact (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (nz : a ≠ 0)
    (hit : cylinderPoint a ∈ zeroLocus I) : surviving s u (a^2) := by
  rcases contact spec inc large nz hit with h | h
  · exact Or.inr ⟨by exact_mod_cast collision_only spec inc large hit h,h⟩
  exact Or.inl h

end
end Ericksen.AppendixJ.Plus
