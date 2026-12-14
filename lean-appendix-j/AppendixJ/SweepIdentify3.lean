import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

open Balance

theorem identify3 (u : ℝ) (j : Fin 14) :
    value u (column j 3) = matrixOn u (arrange 3) (arrange j) := by
  fin_cases j
  · change value u [0,-4,16,-4] = -4*u^3 + 16*u^2 - 4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [-4,-8,-8,-8,-4] = -4*u^4 - 8*u^3 - 8*u^2 - 8*u - 4
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,12,52,56,52,12] = 12*u^5 + 52*u^4 + 56*u^3 + 52*u^2 + 12*u
    norm_num [value]; ring
  · change value u [4,52,72,52,4] = 4*u^4 + 52*u^3 + 72*u^2 + 52*u + 4
    norm_num [value]; ring
  · change value u [0,0,-16,-16] = -16*u^3 - 16*u^2
    norm_num [value]; ring
  · change value u [-12,-48,-72,-48,-12] = -12*u^4 - 48*u^3 - 72*u^2 - 48*u - 12
    norm_num [value]; ring
  · change value u [0,16,-8,-8,16] = 16*u^4 - 8*u^3 - 8*u^2 + 16*u
    norm_num [value]; ring
  · change value u [0,0,4,4] = 4*u^3 + 4*u^2
    norm_num [value]; ring
  · change value u [0,8,16,8] = 8*u^3 + 16*u^2 + 8*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [12,-8,-40,-8,12] = 12*u^4 - 8*u^3 - 40*u^2 - 8*u + 12
    norm_num [value]; ring
  · change value u [4,0,-8,0,4] = 4*u^4 - 8*u^2 + 4
    norm_num [value]; ring

theorem identify4 (u : ℝ) (j : Fin 14) :
    value u (column j 4) = matrixOn u (arrange 4) (arrange j) := by
  fin_cases j
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-4] = -4*u
    norm_num [value]; ring
  · change value u [8,8] = 8*u + 8
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-4] = -4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [2,2] = 2*u + 2
    norm_num [value]; ring
  · change value u [4,4] = 4*u + 4
    norm_num [value]; ring
  · change value u [-12,-12] = -12*u - 12
    norm_num [value]; ring
  · change value u [4,4] = 4*u + 4
    norm_num [value]; ring

theorem identify5 (u : ℝ) (j : Fin 14) :
    value u (column j 5) = matrixOn u (arrange 5) (arrange j) := by
  fin_cases j
  · change value u [32,20,20,32] = 32*u^3 + 20*u^2 + 20*u + 32
    norm_num [value]; ring
  · change value u [0,16,28,16] = 16*u^3 + 28*u^2 + 16*u
    norm_num [value]; ring
  · change value u [-28,-72,-72,-28] = -28*u^3 - 72*u^2 - 72*u - 28
    norm_num [value]; ring
  · change value u [0,0,0,4] = 4*u^3
    norm_num [value]; ring
  · change value u [0,8,112,112,8] = 8*u^4 + 112*u^3 + 112*u^2 + 8*u
    norm_num [value]; ring
  · change value u [4,112,112,4] = 4*u^3 + 112*u^2 + 112*u + 4
    norm_num [value]; ring
  · change value u [0,8,16,8] = 8*u^3 + 16*u^2 + 8*u
    norm_num [value]; ring
  · change value u [-40,-60,-60,-40] = -40*u^3 - 60*u^2 - 60*u - 40
    norm_num [value]; ring
  · change value u [0,20,36,20] = 20*u^3 + 36*u^2 + 20*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-18,-18] = -18*u^2 - 18*u
    norm_num [value]; ring
  · change value u [-16,8,8,-16] = -16*u^3 + 8*u^2 + 8*u - 16
    norm_num [value]; ring
  · change value u [16,60,60,16] = 16*u^3 + 60*u^2 + 60*u + 16
    norm_num [value]; ring
  · change value u [-12,8,8,-12] = -12*u^3 + 8*u^2 + 8*u - 12
    norm_num [value]; ring

end
end Ericksen.AppendixJ.Sweep
