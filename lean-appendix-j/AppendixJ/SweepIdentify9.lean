import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 230000

open Balance

theorem identify9 (u : ℝ) (j : Fin 14) :
    value u (column j 9) = matrixOn u (arrange 9) (arrange j) := by
  fin_cases j
  · change value u [0,64,234,344,234,64] = 64*u^5 + 234*u^4 + 344*u^3 + 234*u^2 + 64*u
    norm_num [value]; ring
  · change value u [0,0,42,112,112,42] = 42*u^5 + 112*u^4 + 112*u^3 + 42*u^2
    norm_num [value]; ring
  · change value u [-4,-56,-180,-256,-180,-56,-4] = -4*u^6 - 56*u^5 - 180*u^4 - 256*u^3 - 180*u^2 - 56*u - 4
    norm_num [value]; ring
  · change value u [0,0,0,4,10,10,4] = 4*u^6 + 10*u^5 + 10*u^4 + 4*u^3
    norm_num [value]; ring
  · change value u [0,-2,2,30,48,30,2,-2] = -2*u^7 + 2*u^6 + 30*u^5 + 48*u^4 + 30*u^3 + 2*u^2 - 2*u
    norm_num [value]; ring
  · change value u [4,18,58,84,58,18,4] = 4*u^6 + 18*u^5 + 58*u^4 + 84*u^3 + 58*u^2 + 18*u + 4
    norm_num [value]; ring
  · change value u [0,0,32,80,80,32] = 32*u^5 + 80*u^4 + 80*u^3 + 32*u^2
    norm_num [value]; ring
  · change value u [2,-42,-168,-248,-168,-42,2] = 2*u^6 - 42*u^5 - 168*u^4 - 248*u^3 - 168*u^2 - 42*u + 2
    norm_num [value]; ring
  · change value u [0,2,-34,-138,-138,-34,2] = 2*u^6 - 34*u^5 - 138*u^4 - 138*u^3 - 34*u^2 + 2*u
    norm_num [value]; ring
  · change value u [0,0,-6,-16,-16,-6] = -6*u^5 - 16*u^4 - 16*u^3 - 6*u^2
    norm_num [value]; ring
  · change value u [0,-33,-128,-190,-128,-33] = -33*u^5 - 128*u^4 - 190*u^3 - 128*u^2 - 33*u
    norm_num [value]; ring
  · change value u [0,-30,-110,-160,-110,-30] = -30*u^5 - 110*u^4 - 160*u^3 - 110*u^2 - 30*u
    norm_num [value]; ring
  · change value u [-2,30,108,152,108,30,-2] = -2*u^6 + 30*u^5 + 108*u^4 + 152*u^3 + 108*u^2 + 30*u - 2
    norm_num [value]; ring
  · change value u [4,-80,-364,-560,-364,-80,4] = 4*u^6 - 80*u^5 - 364*u^4 - 560*u^3 - 364*u^2 - 80*u + 4
    norm_num [value]; ring

theorem identify10 (u : ℝ) (j : Fin 14) :
    value u (column j 10) = matrixOn u (arrange 10) (arrange j) := by
  fin_cases j
  · change value u [0,18,20,0,20,18] = 18*u^5 + 20*u^4 + 20*u^2 + 18*u
    norm_num [value]; ring
  · change value u [0,0,6,60,60,6] = 6*u^5 + 60*u^4 + 60*u^3 + 6*u^2
    norm_num [value]; ring
  · change value u [2,0,-70,-136,-70,0,2] = 2*u^6 - 70*u^4 - 136*u^3 - 70*u^2 + 2
    norm_num [value]; ring
  · change value u [0,0,0,-2,4,4,-2] = -2*u^6 + 4*u^5 + 4*u^4 - 2*u^3
    norm_num [value]; ring
  · change value u [0,0,-2,146,300,146,-2] = -2*u^6 + 146*u^5 + 300*u^4 + 146*u^3 - 2*u^2
    norm_num [value]; ring
  · change value u [-2,-20,54,148,54,-20,-2] = -2*u^6 - 20*u^5 + 54*u^4 + 148*u^3 + 54*u^2 - 20*u - 2
    norm_num [value]; ring
  · change value u [0,0,0,24,24] = 24*u^4 + 24*u^3
    norm_num [value]; ring
  · change value u [0,-28,-126,-196,-126,-28] = -28*u^5 - 126*u^4 - 196*u^3 - 126*u^2 - 28*u
    norm_num [value]; ring
  · change value u [0,-2,4,76,76,4,-2] = -2*u^6 + 4*u^5 + 76*u^4 + 76*u^3 + 4*u^2 - 2*u
    norm_num [value]; ring
  · change value u [0,0,1,1,1,1] = u^5 + u^4 + u^3 + u^2
    norm_num [value]; ring
  · change value u [0,7,2,-10,2,7] = 7*u^5 + 2*u^4 - 10*u^3 + 2*u^2 + 7*u
    norm_num [value]; ring
  · change value u [0,-10,10,40,10,-10] = -10*u^5 + 10*u^4 + 40*u^3 + 10*u^2 - 10*u
    norm_num [value]; ring
  · change value u [0,0,66,132,66] = 66*u^4 + 132*u^3 + 66*u^2
    norm_num [value]; ring
  · change value u [-2,-12,6,32,6,-12,-2] = -2*u^6 - 12*u^5 + 6*u^4 + 32*u^3 + 6*u^2 - 12*u - 2
    norm_num [value]; ring

theorem identify11 (u : ℝ) (j : Fin 14) :
    value u (column j 11) = matrixOn u (arrange 11) (arrange j) := by
  fin_cases j
  · change value u [0,20,20] = 20*u^2 + 20*u
    norm_num [value]; ring
  · change value u [0,8,20,8] = 8*u^3 + 20*u^2 + 8*u
    norm_num [value]; ring
  · change value u [-36,-120,-120,-36] = -36*u^3 - 120*u^2 - 120*u - 36
    norm_num [value]; ring
  · change value u [0,0,0,-4] = -4*u^3
    norm_num [value]; ring
  · change value u [0,16,32,32,16] = 16*u^4 + 32*u^3 + 32*u^2 + 16*u
    norm_num [value]; ring
  · change value u [20,48,48,20] = 20*u^3 + 48*u^2 + 48*u + 20
    norm_num [value]; ring
  · change value u [0,-8,-16,-8] = -8*u^3 - 16*u^2 - 8*u
    norm_num [value]; ring
  · change value u [-16,-60,-60,-16] = -16*u^3 - 60*u^2 - 60*u - 16
    norm_num [value]; ring
  · change value u [0,4,12,4] = 4*u^3 + 12*u^2 + 4*u
    norm_num [value]; ring
  · change value u [] = 0
    norm_num [value]
  · change value u [-8,2,2,-8] = -8*u^3 + 2*u^2 + 2*u - 8
    norm_num [value]; ring
  · change value u [0,-24,-24] = -24*u^2 - 24*u
    norm_num [value]; ring
  · change value u [16,36,36,16] = 16*u^3 + 36*u^2 + 36*u + 16
    norm_num [value]; ring
  · change value u [-28,-80,-80,-28] = -28*u^3 - 80*u^2 - 80*u - 28
    norm_num [value]; ring

end
end Ericksen.AppendixJ.Sweep
