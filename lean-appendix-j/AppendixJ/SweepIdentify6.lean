import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

open Balance

theorem identify6 (u : ℝ) (j : Fin 14) :
    value u (column j 6) = matrixOn u (arrange 6) (arrange j) := by
  fin_cases j
  · change value u [-64,-116,-64] = -64*u^2 - 116*u - 64
    norm_num [value]; ring
  · change value u [0,-32,-32] = -32*u^2 - 32*u
    norm_num [value]; ring
  · change value u [60,120,60] = 60*u^2 + 120*u + 60
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,8,4,8] = 8*u^3 + 4*u^2 + 8*u
    norm_num [value]; ring
  · change value u [-20,-52,-20] = -20*u^2 - 52*u - 20
    norm_num [value]; ring
  · change value u [0,-16,-16] = -16*u^2 - 16*u
    norm_num [value]; ring
  · change value u [56,112,56] = 56*u^2 + 112*u + 56
    norm_num [value]; ring
  · change value u [0,-60,-60] = -60*u^2 - 60*u
    norm_num [value]; ring
  · change value u [0,2,2] = 2*u^2 + 2*u
    norm_num [value]; ring
  · change value u [-4,-8,-4] = -4*u^2 - 8*u - 4
    norm_num [value]; ring
  · change value u [32,64,32] = 32*u^2 + 64*u + 32
    norm_num [value]; ring
  · change value u [-32,-64,-32] = -32*u^2 - 64*u - 32
    norm_num [value]; ring
  · change value u [-12,-24,-12] = -12*u^2 - 24*u - 12
    norm_num [value]; ring

theorem identify7 (u : ℝ) (j : Fin 14) :
    value u (column j 7) = matrixOn u (arrange 7) (arrange j) := by
  fin_cases j
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-4] = -4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [] = 0
    norm_num [value]
  · change value u [8,8] = 8*u + 8
    norm_num [value]; ring
  · change value u [0,-8] = -8*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-4] = -4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [-2,-2] = -2*u - 2
    norm_num [value]; ring
  · change value u [4,4] = 4*u + 4
    norm_num [value]; ring
  · change value u [-12,-12] = -12*u - 12
    norm_num [value]; ring
  · change value u [4,4] = 4*u + 4
    norm_num [value]; ring

theorem identify8 (u : ℝ) (j : Fin 14) :
    value u (column j 8) = matrixOn u (arrange 8) (arrange j) := by
  fin_cases j
  · change value u [0,12,12,12] = 12*u^3 + 12*u^2 + 12*u
    norm_num [value]; ring
  · change value u [0,0,-20,-20] = -20*u^3 - 20*u^2
    norm_num [value]; ring
  · change value u [4,56,120,56,4] = 4*u^4 + 56*u^3 + 120*u^2 + 56*u + 4
    norm_num [value]; ring
  · change value u [0,0,0,-4,-4] = -4*u^4 - 4*u^3
    norm_num [value]; ring
  · change value u [0,0,-16,-20,-16] = -16*u^4 - 20*u^3 - 16*u^2
    norm_num [value]; ring
  · change value u [-4,-64,-108,-64,-4] = -4*u^4 - 64*u^3 - 108*u^2 - 64*u - 4
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [0,-4,-8,-4] = -4*u^3 - 8*u^2 - 4*u
    norm_num [value]; ring
  · change value u [0,-4,36,36,-4] = -4*u^4 + 36*u^3 + 36*u^2 - 4*u
    norm_num [value]; ring
  · change value u [0,0,2,2] = 2*u^3 + 2*u^2
    norm_num [value]; ring
  · change value u [0,30,52,30] = 30*u^3 + 52*u^2 + 30*u
    norm_num [value]; ring
  · change value u [0,0,8] = 8*u^2
    norm_num [value]; ring
  · change value u [0,-12,-24,-12] = -12*u^3 - 24*u^2 - 12*u
    norm_num [value]; ring
  · change value u [-4,48,120,48,-4] = -4*u^4 + 48*u^3 + 120*u^2 + 48*u - 4
    norm_num [value]; ring

end
end Ericksen.AppendixJ.Sweep
