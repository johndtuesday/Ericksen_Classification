import AppendixJ.AxialRows0
import AppendixJ.AxialRows1
import AppendixJ.AxialRows2
import AppendixJ.AxialRows3
import AppendixJ.AxialRows4
import AppendixJ.AxialRows5

namespace Ericksen.AppendixJ.Axial
open Radix
set_option maxHeartbeats 48000000
set_option maxRecDepth 30000
noncomputable section

def source : Fin 21 → Source :=
  ![source3, source13, source24, source32, source41, source44, source53, source56, source57, source80, source97, source113, source130, source156, source178, source181, source182, source298, source592, source677, source681]

theorem index_list : (List.ofFn fun i => (source i).index) =
    [3, 13, 24, 32, 41, 44, 53, 56, 57, 80, 97, 113, 130, 156, 178, 181, 182, 298, 592, 677, 681] := by decide +kernel

theorem small (i : Fin 21) : ((source i).quadratic.all fun z => Minus.Sparse.small 7 z.1) = true := by
  fin_cases i <;> decide +kernel

abbrev Recipe := List (Form × Fin 21 × Option (Fin 7))

def column : Fin 21 × Option (Fin 7) → Column
  | (i,none) => direct (source i)
  | (i,some j) => multiple (source i) j

def packet (w : Recipe) : Packet := w.map (fun z => (z.1, column z.2))

def allowed (mixedCase : Bool) : Fin 21 × Option (Fin 7) → Bool
  | (i,none) => (!mixedCase) && (source i).direct
  | (_,some j) => (!mixedCase) || decide (j = 1 ∨ j = 2 ∨ j = 3)

end
end Ericksen.AppendixJ.Axial
