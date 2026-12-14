import AppendixJ.RadixEngine

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

open Jet
variable {s h u : ℝ} {v w m : ℂ} (ok : Domain s h u)
include ok

theorem read_back {A : Fin 27 → Four} {R : Fin 27 → ℂ} {a : Fin 2 → Four} {t : Fin 2 → ℂ}
    (ha : ∀ i, read4 h u v w (A i) = m * R i)
    (ht : ∀ j, read4 h u v w (a j) = m * t j) (i : Fin 3) (j : Fin 6) :
    read4 h u v w (backBlock A a i j) =
      (weight s h u*m) * restore (-(h:ℂ)) R t i j := by
  fin_cases i <;> fin_cases j <;>
    simp [backBlock,restore,ha,ht,read_plus,read_times,read_inject,
      den1 ok,den44 ok,den47 ok,den51 ok,den52 ok,den53 ok,
      den54 ok,den55 ok,den56 ok] <;> ring

end
end Ericksen.AppendixJ.Radix
