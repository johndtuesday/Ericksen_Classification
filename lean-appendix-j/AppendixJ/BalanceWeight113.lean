import AppendixJ.BalanceWeights
import AppendixJ.PolarVector

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem change113 (m d a : ℂ) :
    m*Polar.candidate113 (1+m*d+d) (1+m*d) a =
    d^6*b113 m ((1+m*d+d)*m) a := by
  unfold Polar.candidate113 b113
  ring

end
end Ericksen.AppendixJ.Balance
