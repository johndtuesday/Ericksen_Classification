import AppendixJ.RadixBlocks
import AppendixJ.JetRestore

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

open Jet
variable {s h u : ℝ} {v w m : ℂ} (ok : Domain s h u)
include ok

theorem read_symbol {y : Fin 6 → Four} {q : Fin 6 → ℂ}
    (hy : ∀ j, read4 h u v w (y j) = m * q j) (k : Fin 27) :
    read4 h u v w (symbolBlock k y) =
      (weight s h u*m) * labelSymbol (-(h:ℂ)) k q := by
  fin_cases k <;>
    simp [symbolBlock,labelSymbol,hy,read_plus,read_times,read_inject,
      den1 ok,den44 ok,den45 ok,den46 ok,den47 ok,den48 ok,
      den49 ok,den50 ok] <;> ring

end
end Ericksen.AppendixJ.Radix
