import AppendixJ.MinusProfile
import AppendixJ.NormalSix
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (spec : Angle.Simple s u)
include spec

theorem seed7 (a : ℂ) : TraceAt s u a 7 := by
  have f := Normal.forcing spec a
  refine ⟨condition_base f 0 (by decide),fun z => ?_⟩
  change varC a z (condition s u 0) = _
  rw [row7 spec f]
  simp [profile,Pivot.first,delta,diff,slope]
  ring

theorem seed18 (a : ℂ) : TraceAt s u a 18 := by
  have f := Normal.forcing spec a
  refine ⟨condition_base f 11 (by decide),fun z => ?_⟩
  change varC a z (condition s u 11) = _
  rw [row18 spec f]
  simp [profile,Pivot.first,delta,diff,slope]
  ring

theorem seed40 (a : ℂ) : TraceAt s u a 40 := by
  have f := Normal.forcing spec a
  refine ⟨condition_base f 33 (by decide),fun z => ?_⟩
  change varC a z (condition s u 33) = _
  have hp := (coordinates spec).hp
  apply mul_left_cancel₀ hp
  rw [row40 spec f]
  simp [profile,diff,slope]
  field_simp
  ring

theorem seed44 (a : ℂ) : TraceAt s u a 44 := by
  have f := Normal.forcing spec a
  refine ⟨condition_base f 37 (by decide),fun z => ?_⟩
  change varC a z (condition s u 37) = _
  have e : u*Pivot.scale s u*gap s u = ratio s u+1 := by
    unfold Pivot.scale ratio gap
    field_simp [sub_ne_zero.mpr spec.u1,sub_ne_zero.mpr spec.su]
    ring
  have hp := (coordinates spec).hp
  apply mul_left_cancel₀ hp
  rw [row44 spec f]
  simp [profile,diff,slope]
  field_simp
  rw [show ratio s u+1 = _ from e.symm]
  ring


end
end Ericksen.AppendixJ.Minus
