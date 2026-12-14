import AppendixJ.RadixFlow
import AppendixJ.RadixPolar

namespace Ericksen.AppendixJ.Radix
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

open Jet
variable {s h u : ℝ} {v w m : ℂ} (ok : Domain s h u)
include ok

theorem read_normal (hv : v^2 = (h:ℂ)-1) (hw : w^2 = -(h:ℂ))
    {a : Fin 9 → Four} {x : Fin 9 → ℂ}
    (ha : ∀ i, read4 h u v w (a i) = m * x i) (k : Fin 27) :
    read4 h u v w (normalBlock a k) =
      (weight s h u*m) * polar ![(s:ℂ),1,(u:ℂ)] (centerHead v w) x k := by
  fin_cases k <;>
    simp [normalBlock,polar,read_head hv hw,ha,read_plus,read_times,read_inject,
      den0 ok,den1 ok,den2 ok,den3 ok,den4 ok,den5 ok,
      den6 ok,den7 ok,den8 ok,den9 ok,den10 ok,den11 ok,
      den12 ok,den13 ok,den14 ok,den15 ok,den16 ok,den17 ok,
      den18 ok,den19 ok,den20 ok,den21 ok,den22 ok,den23 ok,
      den24 ok,den25 ok,den26 ok,den27 ok,den28 ok,den29 ok,
      den30 ok,den31 ok,den32 ok,den33 ok,den34 ok,den35 ok,
      den36 ok,den37 ok,den38 ok,den39 ok,den40 ok,den41 ok,
      den42 ok,den43 ok] <;> ring

end
end Ericksen.AppendixJ.Radix
