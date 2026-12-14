import AppendixJ.ThirdRanks
import AppendixJ.MinusFirst
import AppendixJ.MinusComparison
import AppendixJ.MinusOpen
import AppendixJ.MinusEqual

namespace Ericksen.AppendixJ.Minus
open Section Pivot
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {s u : ℝ} {a : ℂ}

theorem domain (spec : Angle.Simple s u) (e : a^2 = Third.rankValue s u) :
    Domain s u a := by
  refine ⟨spec,?_⟩
  have ne := sub_ne_zero.mpr spec.su
  have un := sub_ne_zero.mpr spec.u1
  have nz := spec.s0
  rw [e,Third.rankValue,ratio,gap]
  field_simp

theorem open_section (spec : Angle.Simple s u) (pos : 0 < s) (off : s ≠ u^2)
    (e : a^2 = Third.rankValue s u) (q : Comparison s u a) :
    Relative s u a minusSection := by
  have c := domain spec e
  have sp : (s:ℂ)+1 ≠ 0 := by exact_mod_cast (show s+1 ≠ 0 by positivity)
  have l := away c (by exact_mod_cast off) sp
  exact relative false c (first spec) (by simp) q (ordinaryPowers l)

theorem progression_section (spec : Angle.Simple s u) (eq : s = u^2)
    (e : a^2 = Third.rankValue s u) (good : a^2 ≠ 11) (q : Comparison s u a) :
    Relative s u a minusCollisionSection := by
  have c := domain spec e
  have r := (progression c).mpr (by exact_mod_cast eq)
  refine relative true c (first spec) (fun _ => r) q ?_
  rw [r]
  exact collisionPowers (r ▸ c.units) good

end
end Ericksen.AppendixJ.Minus
