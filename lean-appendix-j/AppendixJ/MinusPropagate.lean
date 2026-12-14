import AppendixJ.MinusCore5
import AppendixJ.MinusLower
import AppendixJ.MinusFlat0

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}


theorem start5 (spec : Angle.Simple s u) (a : ℂ) : Starts a (core5 s u)
    (fun y => (Pivot.scale s u-1)*qb (gap s u) (Pivot.scale s u) y) := by
  have f := lower5 spec a
  rw [TraceAt,as5] at f
  exact ⟨f.1,fun z => f.2 z,readCore5 spec a⟩

theorem at15 (spec : Angle.Simple s u) (a : ℂ) : Starts a (condition s u 8)
    (Quadratic.next s u a 0 3 (fun y => (Pivot.scale s u-1)*qb (gap s u) (Pivot.scale s u) y)) := by
  have e : condition s u 8 = spatial (metric s u) 0 (core5 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core5,dsmul]
  rw [e]
  exact propagate spec (gradeCore5 _ _) (start5 spec a) 0

theorem at26 (spec : Angle.Simple s u) (a : ℂ) : Starts a (condition s u 19)
    (Quadratic.next s u a 1 3 (fun y => (Pivot.scale s u-1)*qb (gap s u) (Pivot.scale s u) y)) := by
  have e : condition s u 19 = spatial (metric s u) 1 (core5 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core5,dsmul]
  rw [e]
  exact propagate spec (gradeCore5 _ _) (start5 spec a) 1

theorem at37 (spec : Angle.Simple s u) (a : ℂ) : Starts a (condition s u 30)
    (Quadratic.next s u a 2 3 (fun y => (Pivot.scale s u-1)*qb (gap s u) (Pivot.scale s u) y)) := by
  have e : condition s u 30 = spatial (metric s u) 2 (core5 s u) := by
    simp [condition,Jet.residual,scale_eq,as_derivative,core5,dsmul]
  rw [e]
  exact propagate spec (gradeCore5 _ _) (start5 spec a) 2

end
end Ericksen.AppendixJ.Minus
