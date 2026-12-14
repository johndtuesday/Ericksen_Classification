import AppendixJ.EndptComparison
import AppendixJ.RadixGapCover
import AppendixJ.EndptMatch1
import AppendixJ.EndptMatch3
import AppendixJ.EndptMatch5
import AppendixJ.EndptMatch6
import AppendixJ.EndptMatch10
import AppendixJ.EndptMatch13
import AppendixJ.EndptMatch17
import AppendixJ.EndptMatch21
import AppendixJ.EndptMatch32
import AppendixJ.EndptMatch35
import AppendixJ.EndptMatch39
import AppendixJ.EndptMatch41
import AppendixJ.EndptMatch88
import AppendixJ.EndptMatch89
import AppendixJ.EndptMatch99
import AppendixJ.EndptMatch109
import AppendixJ.EndptMatch111
import AppendixJ.EndptMatch121
import AppendixJ.EndptMatch123
import AppendixJ.EndptMatch131
import AppendixJ.EndptMatch143
import AppendixJ.EndptMatch156
import AppendixJ.EndptMatch165
import AppendixJ.EndptMatch177
import AppendixJ.EndptMatch181

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

open Radix
/-- Original coframe indices for the comparisons still needed. -/
def outstanding : Fin 15 → Fin 40 := ![8,13,14,15,16,17,18,24,29,33,34,36,37,38,39]
def proved : Fin 25 → Fin 40 := ![0,1,2,3,4,5,6,7,9,10,11,12,19,20,21,22,23,25,26,27,28,30,31,32,35]

theorem outstanding_indices : index ∘ outstanding = ![29,43,44,47,51,53,56,113,145,178,179,190,192,199,212] := by
  funext i
  fin_cases i <;> rfl

theorem partition : Function.Injective outstanding ∧ Function.Injective proved ∧
    (∀ i j, outstanding i ≠ proved j) ∧
    ∀ j, (∃ i, outstanding i = j) ∨ ∃ i, proved i = j := by
  unfold Function.Injective
  decide +kernel

def Remaining (s u : ℝ) := ∀ k, Entry s u (outstanding k)

variable {s u : ℝ} (spec : Angle.Simple s u)
include spec

theorem verified : ∀ k, Entry s u (proved k) := by
  intro k
  fin_cases k
  · exact comparison1 spec
  · exact comparison3 spec
  · exact comparison5 spec
  · exact comparison6 spec
  · exact comparison10 spec
  · exact comparison13 spec
  · exact comparison17 spec
  · exact comparison21 spec
  · exact comparison32 spec
  · exact comparison35 spec
  · exact comparison39 spec
  · exact comparison41 spec
  · exact comparison88 spec
  · exact comparison89 spec
  · exact comparison99 spec
  · exact comparison109 spec
  · exact comparison111 spec
  · exact comparison121 spec
  · exact comparison123 spec
  · exact comparison131 spec
  · exact comparison143 spec
  · exact comparison156 spec
  · exact comparison165 spec
  · exact comparison177 spec
  · exact comparison181 spec

theorem complete (r : Remaining s u) : Comparison s u := by
  intro j
  rcases partition.2.2.2 j with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact r k
  · exact verified spec k

theorem sections (r : Remaining s u) : Gap.Sections s u := by
  obtain ⟨a,b,d,g⟩ := gates spec
  have t := complete spec r
  exact ⟨fun n => relative .first spec (by simp) t (a n),
    fun n => relative .second spec (by simp) t (b n),
    fun n => relative .third spec (by simp) t (d n),
    fun eq n => relative .gap spec (fun _ => special spec eq) t (g eq n)⟩

theorem endpoint (r : Remaining s u) : Endpoint s u (Gap.denominators s u) :=
  Gap.endpoint (sections spec r)

end
end Ericksen.AppendixJ.Ends
