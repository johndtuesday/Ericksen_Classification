import AppendixJ.BalanceFactors
import AppendixJ.BalanceTable
import AppendixJ.PolarSeparation

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem cancel3 (m p a : ℂ) (hm : m ≠ 0) (ha : a ≠ 0) (hr : a^2*p-1 ≠ 0) :
    Polar.pairing (weights m p a) (column3 m p a) = 0 := by
  simp [Polar.pairing_eq,Fin.sum_univ_succ,weights,column3,mixed]
  rw [factor32,factor35,factor53,factor113,factor192]
  apply clear _ _ _ _ _ _ _ _ _ _ _ _ _ hm ha hr
  unfold part32 part35 part53 part113 part192
  ring

end
end Ericksen.AppendixJ.Balance
