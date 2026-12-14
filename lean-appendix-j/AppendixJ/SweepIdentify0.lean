import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

open Balance

theorem identify0 (u : ℝ) (j : Fin 14) :
    value u (column j 0) = matrixOn u (arrange 0) (arrange j) := by
  fin_cases j
  · change value u [8,8] = 8*u + 8
    norm_num [value]; ring
  · change value u [0,4] = 4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [-8,-8] = -8*u - 8
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [-16,-16] = -16*u - 16
    norm_num [value]; ring
  · change value u [0,4] = 4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [2,2] = 2*u + 2
    norm_num [value]; ring
  · change value u [-4,-4] = -4*u - 4
    norm_num [value]; ring
  · change value u [-4,-4] = -4*u - 4
    norm_num [value]; ring
  · change value u [4,4] = 4*u + 4
    norm_num [value]; ring

theorem identify1 (u : ℝ) (j : Fin 14) :
    value u (column j 1) = matrixOn u (arrange 1) (arrange j) := by
  fin_cases j
  · change value u [-64,-124,-64] = -64*u^2 - 124*u - 64
    norm_num [value]; ring
  · change value u [0,-32,-32] = -32*u^2 - 32*u
    norm_num [value]; ring
  · change value u [4,0,4] = 4*u^2 + 4
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,8,4,8] = 8*u^3 + 4*u^2 + 8*u
    norm_num [value]; ring
  · change value u [60,100,60] = 60*u^2 + 100*u + 60
    norm_num [value]; ring
  · change value u [0,-32,-32] = -32*u^2 - 32*u
    norm_num [value]; ring
  · change value u [56,104,56] = 56*u^2 + 104*u + 56
    norm_num [value]; ring
  · change value u [0,36,36] = 36*u^2 + 36*u
    norm_num [value]; ring
  · change value u [0,2,2] = 2*u^2 + 2*u
    norm_num [value]; ring
  · change value u [0,8] = 8*u
    norm_num [value]; ring
  · change value u [48,80,48] = 48*u^2 + 80*u + 48
    norm_num [value]; ring
  · change value u [-32,-64,-32] = -32*u^2 - 64*u - 32
    norm_num [value]; ring
  · change value u [92,168,92] = 92*u^2 + 168*u + 92
    norm_num [value]; ring

theorem identify2 (u : ℝ) (j : Fin 14) :
    value u (column j 2) = matrixOn u (arrange 2) (arrange j) := by
  fin_cases j
  · change value u [0,-12,0,-12] = -12*u^3 - 12*u
    norm_num [value]; ring
  · change value u [0,0,-4,-4] = -4*u^3 - 4*u^2
    norm_num [value]; ring
  · change value u [-4,-4,0,-4,-4] = -4*u^4 - 4*u^3 - 4*u - 4
    norm_num [value]; ring
  · change value u [0,0,0,-4,-4] = -4*u^4 - 4*u^3
    norm_num [value]; ring
  · change value u [0,8,32,24,32,8] = 8*u^5 + 32*u^4 + 24*u^3 + 32*u^2 + 8*u
    norm_num [value]; ring
  · change value u [4,20,8,20,4] = 4*u^4 + 20*u^3 + 8*u^2 + 20*u + 4
    norm_num [value]; ring
  · change value u [0,0,-16,-16] = -16*u^3 - 16*u^2
    norm_num [value]; ring
  · change value u [-8,-28,-40,-28,-8] = -8*u^4 - 28*u^3 - 40*u^2 - 28*u - 8
    norm_num [value]; ring
  · change value u [0,12,-24,-24,12] = 12*u^4 - 24*u^3 - 24*u^2 + 12*u
    norm_num [value]; ring
  · change value u [0,0,4,4] = 4*u^3 + 4*u^2
    norm_num [value]; ring
  · change value u [0,14,28,14] = 14*u^3 + 28*u^2 + 14*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [8,-12,-40,-12,8] = 8*u^4 - 12*u^3 - 40*u^2 - 12*u + 8
    norm_num [value]; ring
  · change value u [4,-20,-48,-20,4] = 4*u^4 - 20*u^3 - 48*u^2 - 20*u + 4
    norm_num [value]; ring

end
end Ericksen.AppendixJ.Sweep
