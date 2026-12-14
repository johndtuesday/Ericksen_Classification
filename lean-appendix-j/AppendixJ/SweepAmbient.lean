import AppendixJ.SweepLine
import AppendixJ.ThirdAmbient

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
set_option synthInstance.maxHeartbeats 320000
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) {m : Fin 3} {a b : ℂ}

include H hs hu lo co q

theorem through_point (hit : cylinderState m a b ∈ zeroLocus I)
    (off : Third.mixing m a b ∉ axisSet ![(s:ℂ),1,(u:ℂ)] m) :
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
  exact off (axis_hit F (H.full_frame hs hu lo co q large) pos large
    (Third.component_orbit H hs hu lo co q large hit))

end
end Ericksen.AppendixJ.Sweep
