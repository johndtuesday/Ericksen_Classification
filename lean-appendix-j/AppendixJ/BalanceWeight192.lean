import AppendixJ.BalanceWeights
import AppendixJ.PolarVector

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem change192 (m d a : ℂ) :
    m*Polar.candidate192 (1+m*d+d) (1+m*d) a =
    d^6*b192 m ((1+m*d+d)*m) a := by
  unfold Polar.candidate192 b192
  ring

end
end Ericksen.AppendixJ.Balance
