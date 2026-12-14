import AppendixJ.PlusCount
import AppendixJ.PlusSection
import AppendixJ.SweepAngles

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Jet
variable {s u : ℝ} {a : ℂ} {I : Ideal P}
    (spec : Angle.Simple s u)
include spec

theorem positive_root (e : a^2 = -Third.rankValue s u) :
    Domain s u a ∧ r s u a = -1 := by
  have h := (Third.plus_iff spec).mpr e
  have n := sub_ne_zero.mpr spec.su
  have v : r s u a = -1 := by
    apply mul_left_cancel₀ n
    rw [r,ratio,gap]
    field_simp [n]
    linear_combination h
  have z : a ≠ 0 := fun b => neg_ne_zero.mpr (Third.rank_ne spec)
    (by rw [← e,b]; norm_num)
  refine ⟨⟨spec,z,?_⟩,v⟩
  change r s u a-1 ≠ 0
  rw [v]; norm_num

end
end Ericksen.AppendixJ.Plus
