import AppendixJ.QuadForceA
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ)
include spec

theorem lowerA : Starts a (seedA s u) (qa a (gap s u) (Pivot.scale s u)) := by
  have f := Normal.forcing spec a
  refine ⟨?_,fun z => ?_,forceA spec a⟩
  · simp [seedA,force_base f,forceBase]
  · have sn := sub_ne_zero.mpr spec.s1
    have un := sub_ne_zero.mpr spec.u1
    simp [seedA,f z 15,f z 5,forceLin,Pivot.scale]
    field_simp
    ring

theorem at32 : Starts a (condition s u 25)
    (next s u a 2 3 (qa a (gap s u) (Pivot.scale s u))) := by
  rw [stage32]
  exact propagate spec gradeA (lowerA spec a) 2

def squareRow (s u a : ℂ) :=
  next s u a 2 4 (next s u a 2 3 (qa a (gap s u) (Pivot.scale s u)))

theorem at156 : Starts a (firstList (metric s u) 156) (squareRow s u a) :=
  propagate spec grade32 (at32 spec a) 2


end
end Ericksen.AppendixJ.Quadratic
