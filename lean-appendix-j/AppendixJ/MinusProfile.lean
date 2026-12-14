import AppendixJ.MinusDomain
import AppendixJ.NormalValues

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

def source (s u : ℂ) := firstList (metric s u)

def diff (s u a : ℂ) := slope a (gap s u) (Pivot.scale s u) (ratio s u) (ratio s u)⁻¹

def TraceAt (s u a : ℂ) (i : Fin 214) :=
  atC a (source s u i) = 0 ∧ ∀ z, varC a z (source s u i) = diff s u a z i

def Flat (a : ℂ) (g : P) :=
  atC a g = 0 ∧ ∀ z, varC a z g = 0

def used (i : Fin 214) := pivot i ∨ i = 52 ∨ ∃ j, index j = i

def First (s u : ℂ) := ∀ a i, used i → TraceAt s u a i

theorem block (s u a : ℂ) (i : Fin 214)
    (hi : i ≠ 56 ∧ i ≠ 79 ∧ i ≠ 178 ∧ i ≠ 179 ∧ i ≠ 213 ∧ ¬pivot i ∧ i ≠ 52)
    (flat : Flat a (source s u i)) : TraceAt s u a i := by
  refine ⟨flat.1,fun z => ?_⟩
  rw [flat.2]
  simp only [pivot,not_or] at hi
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_⟩,_⟩ := hi
  unfold diff slope
  split <;> first | rfl | omega

end
end Ericksen.AppendixJ.Minus
