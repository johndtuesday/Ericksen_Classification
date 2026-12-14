import AppendixJ.JetDeterminants
import AppendixJ.RadixNormal
import AppendixJ.RadixSymbol
import AppendixJ.RadixForce

namespace Ericksen.AppendixJ.Radix
open Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {s h u : ℝ} {v w m : ℂ} (ok : Domain s h u)
  (hv : v^2 = (h:ℂ)-1) (hw : w^2 = -(h:ℂ))

include ok
theorem ratio : labelRatio (ascending s u) = -(h:ℂ) := by
  change ((s:ℂ)-1)/(1-(u:ℂ)) = _
  rw [div_eq_iff ok.u1,ok.eq]
  ring

variable {a : Fin 9 → Four} {b : Fin 6 → Four} {x : Fin 9 → ℂ} {y : Fin 6 → ℂ}
    (ha : ∀ i, read4 h u v w (a i) = m * x i)
    (hb : ∀ i, read4 h u v w (b i) = m * y i)
include hv hw ha hb

theorem read_y (i j) :
    read4 h u v w (stepY a b i j) =
      weight s h u*m * velocity (ascending s u) (centerHead v w) x y i j := by
  rw [stepY,read_plus,read_normal ok hv hw ha,read_symbol ok hb,velocity,ratio ok,mul_add]
  rfl

theorem read_r (k) :
    read4 h u v w (stepR a b k) =
      weight s h u^2*m * reaction (ascending s u) (centerHead v w) x y k := by
  let Y := read_y ok hv hw ha hb
  simp only [stepR,read_minus,read_normal ok hv hw (Y _),read_times,den1 ok,
    read_flow hv hw Y,reaction,ascending]
  ring

omit hv hw ha hb in
theorem read_curl {A : Fin 3 → Fin 6 → Four} {E : Fin 3 → Fin 6 → ℂ}
    (e : ∀ i j, read4 h u v w (A i j) = m * E i j) (k) :
    read4 h u v w (curlStep A k) = weight s h u*m * curlRows (-(h:ℂ)) E k := by
  simp only [curlStep,read_minus,read_symbol ok (e _),curlRows,symbolCurl,mul_sub]

end
end Ericksen.AppendixJ.Radix
