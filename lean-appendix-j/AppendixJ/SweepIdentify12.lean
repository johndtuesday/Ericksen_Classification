import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

open Balance

theorem identify12 (u : ℝ) (j : Fin 14) :
    value u (column j 12) = matrixOn u (arrange 12) (arrange j) := by
  fin_cases j
  · change value u [0,-28,-44,-28] = -28*u^3 - 44*u^2 - 28*u
    norm_num [value]; ring
  · change value u [0,0,-4,-4] = -4*u^3 - 4*u^2
    norm_num [value]; ring
  · change value u [-4,-40,-72,-40,-4] = -4*u^4 - 40*u^3 - 72*u^2 - 40*u - 4
    norm_num [value]; ring
  · change value u [0,0,0,4,4] = 4*u^4 + 4*u^3
    norm_num [value]; ring
  · change value u [0,8,40,52,40,8] = 8*u^5 + 40*u^4 + 52*u^3 + 40*u^2 + 8*u
    norm_num [value]; ring
  · change value u [4,72,124,72,4] = 4*u^4 + 72*u^3 + 124*u^2 + 72*u + 4
    norm_num [value]; ring
  · change value u [0,0,-16,-16] = -16*u^3 - 16*u^2
    norm_num [value]; ring
  · change value u [-8,-4,8,-4,-8] = -8*u^4 - 4*u^3 + 8*u^2 - 4*u - 8
    norm_num [value]; ring
  · change value u [0,12,4,4,12] = 12*u^4 + 4*u^3 + 4*u^2 + 12*u
    norm_num [value]; ring
  · change value u [0,0,2,2] = 2*u^3 + 2*u^2
    norm_num [value]; ring
  · change value u [0,-2,-4,-2] = -2*u^3 - 4*u^2 - 2*u
    norm_num [value]; ring
  · change value u [0,8,16,8] = 8*u^3 + 16*u^2 + 8*u
    norm_num [value]; ring
  · change value u [8,4,-8,4,8] = 8*u^4 + 4*u^3 - 8*u^2 + 4*u + 8
    norm_num [value]; ring
  · change value u [4,0,-8,0,4] = 4*u^4 - 8*u^2 + 4
    norm_num [value]; ring

theorem identify13 (u : ℝ) (j : Fin 14) :
    value u (column j 13) = matrixOn u (arrange 13) (arrange j) := by
  fin_cases j
  · change value u [0,12,36,12] = 12*u^3 + 36*u^2 + 12*u
    norm_num [value]; ring
  · change value u [0,0,-36,-36] = -36*u^3 - 36*u^2
    norm_num [value]; ring
  · change value u [4,80,152,80,4] = 4*u^4 + 80*u^3 + 152*u^2 + 80*u + 4
    norm_num [value]; ring
  · change value u [0,0,0,-4,-4] = -4*u^4 - 4*u^3
    norm_num [value]; ring
  · change value u [0,0,-88,-188,-88] = -88*u^4 - 188*u^3 - 88*u^2
    norm_num [value]; ring
  · change value u [-4,-48,-100,-48,-4] = -4*u^4 - 48*u^3 - 100*u^2 - 48*u - 4
    norm_num [value]; ring
  · change value u [0,0,-16,-16] = -16*u^3 - 16*u^2
    norm_num [value]; ring
  · change value u [0,36,72,36] = 36*u^3 + 72*u^2 + 36*u
    norm_num [value]; ring
  · change value u [0,-4,-76,-76,-4] = -4*u^4 - 76*u^3 - 76*u^2 - 4*u
    norm_num [value]; ring
  · change value u [0,0,2,2] = 2*u^3 + 2*u^2
    norm_num [value]; ring
  · change value u [0,14,28,14] = 14*u^3 + 28*u^2 + 14*u
    norm_num [value]; ring
  · change value u [0,-16,-32,-16] = -16*u^3 - 32*u^2 - 16*u
    norm_num [value]; ring
  · change value u [0,-76,-152,-76] = -76*u^3 - 152*u^2 - 76*u
    norm_num [value]; ring
  · change value u [-4,-16,-24,-16,-4] = -4*u^4 - 16*u^3 - 24*u^2 - 16*u - 4
    norm_num [value]; ring

end
end Ericksen.AppendixJ.Sweep
