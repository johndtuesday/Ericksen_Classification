import AppendixJ.FlashMixed
import AppendixJ.FlashBase0
import AppendixJ.FlashBase1
import AppendixJ.FlashBase2
import AppendixJ.FlashBase3
import AppendixJ.FlashBase4
import AppendixJ.FlashBase5
import AppendixJ.FlashBase6
import AppendixJ.FlashTest3_0
import AppendixJ.FlashTest3_1
import AppendixJ.FlashTest3_2
import AppendixJ.FlashTest80_0
import AppendixJ.FlashTest80_1
import AppendixJ.FlashTest80_2
import AppendixJ.FlashTest156_0
import AppendixJ.FlashTest156_1
import AppendixJ.FlashTest156_2
import AppendixJ.FlashTest298_0

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Axial
variable {s u : ℝ} {a : ℂ}

theorem ready : Ready := by
  intro i
  fin_cases i
  · exact piv0
  · exact piv1
  · exact piv2
  · exact piv3
  · exact piv4
  · exact piv5
  · exact piv6

theorem checked_source (b : Place s u a) (H : PivotGraph s u a) (r : Source)
    (ok : Sound r) : Checked a (extend H) r :=
  ⟨ok.1,sampled b ready H r ok⟩

theorem rows (b : Place s u a) (H : PivotGraph s u a)
    (row : Checked a (extend H) source298) :
    ∀ i : Fin 21, core i → Checked a (extend H) (source i) := by
  intro i h
  rcases h with rfl | rfl | rfl | rfl
  · exact checked_source b H source3 ⟨noLinear3,onTwo3,onThree3⟩
  · exact checked_source b H source80 ⟨noLinear80,onTwo80,onThree80⟩
  · exact checked_source b H source156 ⟨noLinear156,onTwo156,onThree156⟩
  · exact row

end
end Ericksen.AppendixJ.Collision
