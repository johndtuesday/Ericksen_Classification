import AppendixJ.FlashForms113
import AppendixJ.FlashRead01
import AppendixJ.FlashRead02
import AppendixJ.FlashRead12
import AppendixJ.FlashTest113_2
import AppendixJ.FlashTest113Band01
import AppendixJ.FlashTest113Band02
import AppendixJ.FlashTest113Band12

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

open Axial (Y source113 PivotGraph pull extend)
variable {s u : ℝ} {a : ℂ}

theorem quadratic113 (b : Place s u a) (H : PivotGraph s u a) (y : Axial.Y) :
    Polar.sample 2 y (form113 H) = expected113 a y := by
  apply recover_all expected113 decompose113
  · exact fun z => sliced113 b H share113 z _ _ _ (read01 a z) (face113_01 a z) band113_01
  · exact fun z => sliced113 b H share113 z _ _ _ (read02 a z) (face113_02 a z) band113_02
  · exact fun z => sliced113 b H share113 z _ _ _ (read12 a z) (face113_12 a z) band113_12

theorem read_row113 (b : Place s u a) (H : PivotGraph s u a) :
    Checked a (extend H) source113 := by
  refine ⟨noLinear113,quadratic113 b H,?_⟩
  intro x t
  have hi := order_two b source113 noLinear113
  obtain ⟨c,d,e⟩ := lifted_cuts a x t
  rw [pull,Polar.sample_scale,Axial.coefficient H (by decide) (plane_works b ready x t) hi,
    ← plane_value a x t]
  exact comparison b.toRegular (plane_ok a x t) c d e source113 3 _ onThree113

end
end Ericksen.AppendixJ.Collision
