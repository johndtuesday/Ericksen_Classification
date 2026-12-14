import AppendixJ.BalanceWeight32
import AppendixJ.BalanceWeight35
import AppendixJ.BalanceWeight53
import AppendixJ.BalanceWeight80
import AppendixJ.BalanceWeight113
import AppendixJ.BalanceWeight192
import AppendixJ.PolarSeparation

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

local notation "W" => Fin 6 → ℂ

/-- The compact expression differs from the original proposal by
a single scalar, common to all six entries, including at zero entries. -/
theorem change (m d a : ℂ) :
    m • Polar.proposed (1+m*d+d) (1+m*d) a =
      d^6 • weights m ((1+m*d+d)*m) a := by
  funext i
  fin_cases i
  · exact change32 m d a
  · exact change35 m d a
  · exact change53 m d a
  · exact change80 m d a
  · exact change113 m d a
  · exact change192 m d a

theorem rescale (m d a : ℂ) (hm : m ≠ 0) (y : W)
    (h : Polar.pairing (weights m ((1+m*d+d)*m) a) y = 0) :
    Polar.pairing (Polar.proposed (1+m*d+d) (1+m*d) a) y = 0 := by
  have scale (k : ℂ) (b : W) : Polar.pairing (k • b) y = k * Polar.pairing b y := by
    simp only [Polar.pairing_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  apply mul_left_cancel₀ hm
  rw [mul_zero, ← scale,change,scale,h,mul_zero]

end
end Ericksen.AppendixJ.Balance
