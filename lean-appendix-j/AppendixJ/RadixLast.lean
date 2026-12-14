import AppendixJ.RadixEngine
import AppendixJ.JetResidual

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

open Jet
variable {s h u : ℝ} {v w m : ℂ} (ok : Domain s h u)
include ok

theorem read_last {A : Fin 3 → Fin 27 → Four} {B : Fin 3 → Fin 27 → ℂ}
    {a : Fin 3 → Fin 6 → Four} {C : Fin 3 → Fin 6 → ℂ}
    (ha : ∀ i k, read4 h u v w (A i k) = m * B i k)
    (ht : ∀ i j, read4 h u v w (a i j) = m * C i j) (k : Fin 45) :
    read4 h u v w (lastBlock A a k) =
      (weight s h u*m) * residual (-(h:ℂ)) B C k := by
  fin_cases k <;>
    simp [lastBlock,Jet.residual,ha,ht,read_plus,read_times,read_inject,
      den1 ok,den5 ok,den47 ok,den52 ok,den57 ok,den58 ok,
      den59 ok,den60 ok,den61 ok,den62 ok,den63 ok,den64 ok,
      den65 ok,den66 ok,den67 ok,den68 ok,den69 ok,den70 ok,
      den71 ok] <;> ring

end
end Ericksen.AppendixJ.Radix
