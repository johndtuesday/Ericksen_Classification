import AppendixJ.ThirdAxes
import AppendixJ.ThirdOrbit
import AppendixJ.ConeFromCoframe

namespace Ericksen.AppendixJ.Third
open MvPolynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) {m : Fin 3} {a b : ℂ}

include H hs hu lo co q in
theorem component_orbit (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    (hit : cylinderState m a b ∈ zeroLocus I) :
    (H.frameOn hs hu lo co q large).cyl m a b :=
  orbit_of_hit m a b _ ((H.fields q).frame_slots (descending_ruler hs hu lo)
    (H.circuit hs hu lo co q large)) (H.component_stable q).split_weight hit

include H hs hu lo co q in
theorem through_point (test : OneChart) (hit : cylinderState m a b ∈ zeroLocus I)
    (off : mixing m a b ∉ axisSet ![(s:ℂ),1,(u:ℂ)] m) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  letI := q.1.1
  let F := H.frameOn hs hu lo co q large
  have pos : F.positive := by
    intro i
    fin_cases i
    · exact ⟨s,zero_lt_one.trans hs,rfl⟩
    · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
    · exact ⟨u,hu,rfl⟩
  exact off (axis_hit F test (H.full_frame hs hu lo co q large) pos large
    (component_orbit H hs hu lo co q large hit))

end
end Ericksen.AppendixJ.Third
