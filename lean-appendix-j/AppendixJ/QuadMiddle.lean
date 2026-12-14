import AppendixJ.QuadForceB
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ)
include spec

theorem lowerB : Starts a (seedB s u) (qb (gap s u) (Pivot.scale s u)) := by
  have f := Normal.forcing spec a
  refine ⟨?_,fun z => ?_,forceB spec a⟩
  · simp [seedB,force_base f,forceBase]
  · have sn := sub_ne_zero.mpr spec.s1
    have un := sub_ne_zero.mpr spec.u1
    have su := sub_ne_zero.mpr spec.su
    simp only [seedB,map_add,map_smul,f z 24,f z 8,f z 16]
    rw [show Pivot.scale s u-1 = (s-u)/(u-1) by unfold Pivot.scale; field_simp]
    simp [forceLin,Pivot.scale]
    field_simp [spec.s0]
    ring

def middleBase (s u a : ℂ) :=
  next s u a 0 3 (qb (gap s u) (Pivot.scale s u))

theorem at17 : Starts a (condition s u 10) (middleBase s u a) := by
  rw [stage17]
  exact propagate spec gradeB (lowerB spec a) 0

theorem at28 : Starts a (firstList (metric s u) 28)
    (next s u a 1 3 (qb (gap s u) (Pivot.scale s u))) := by
  change Starts a (condition s u 21) _
  rw [stage28]
  exact propagate spec gradeB (lowerB spec a) 1

theorem at76 : Starts a (firstList (metric s u) 76) (middleBase s u a) := by
  change Starts a (spatial (metric s u) 0 (firstList (metric s u) 6)) _
  rw [stage6]
  exact propagate spec gradeB (lowerB spec a) 0

theorem at109 : Starts a (firstList (metric s u) 109)
    (next s u a 0 4 (middleBase s u a)) :=
  propagate spec grade17 (at17 spec a) 0

theorem at110 : Starts a (firstList (metric s u) 110)
    (next s u a 1 4 (middleBase s u a)) :=
  propagate spec grade17 (at17 spec a) 1

end
end Ericksen.AppendixJ.Quadratic
