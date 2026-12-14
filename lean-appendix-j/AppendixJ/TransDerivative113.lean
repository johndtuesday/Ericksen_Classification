import AppendixJ.TransTerminal1
import AppendixJ.TransTerminal2
import AppendixJ.TransConditions1
import AppendixJ.TransConditions2
import AppendixJ.PolarMotion
import AppendixJ.TransForms

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

theorem read_q113 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    quad a z (spatial (metric s u) 1 (condition s u 11)) = q113 m p a z := by
  have f := Normal.forcing d.spec a
  rw [radial_second a z (along f 1) Polar.grade11,shift_eq d.spec]
  simp only [row18 d.spec f,profile,Pivot.first,delta,d.em,d.eh,d.ep,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [polar,read_q18 d a,q18,Pi.add_apply]
  try simp only [show (X (3 : Fin 17) : P) = bx 3 by rfl, show (X (4 : Fin 17) : P) = bx 4 by rfl, show (X (6 : Fin
    17) : P) = bx 6 by rfl, show (X (7 : Fin 17) : P) = bx 7 by rfl, show (X (15 : Fin 17) : P) = tx
    0 by rfl, dir_b, dir_t, read_b1_3 d a, read_b1_4 d a, read_b1_6 d a, read_b1_7 d a, read_g1_1 d
    a, read_g1_2 d a, read_g1_5 d a, read_n1_0 d a, b1_3, b1_4, b1_6, b1_7, g1_1, g1_2, g1_5, n1_0]
  try simp only [Pi.add_apply, read_w1_0 d a, read_w1_1 d a, read_w1_2 d a, read_w1_3 d a, read_w1_4 d a, read_w1_5 d
    a, read_w1_6 d a, read_w1_7 d a, read_w1_8 d a, read_w1_9 d a, read_w1_10 d a, read_w1_11 d a,
    read_w1_13 d a, read_w1_14 d a, read_w1_15 d a, w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7,
    w1_8, w1_9, w1_10, w1_11, w1_13, w1_14, w1_15]
  try simp [rate]
  unfold q113
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  linear_combination
    (16*p*a^2*z 6*z 8 + 56*a^2*z 4*z 13 + 16*a^2*z 6*z 8 + 8*a*z 1*z 16 + 24*a*z 3*z 13 + 38*a*z 7*z 13 +
    28*a*z 11*z 13 - 6*(p⁻¹)*z 4*z 13 + 8*z 0*z 16 + 4*z 2*z 13 - 2*z 6*z 13 + 4*z 8*z 16 - 2*z 10*z 13
    + 6*z 13*z 14) * unit0

end
end Ericksen.AppendixJ.Transverse
