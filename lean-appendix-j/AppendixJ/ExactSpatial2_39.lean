import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactCondition39
import AppendixJ.MinusRadial
import AppendixJ.ExactDifferential39
import AppendixJ.ExactBrackets2
import AppendixJ.ExactRestore2
import AppendixJ.ExactEnd2_0
import AppendixJ.ExactEnd2_1

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

omit c hr in
theorem grade39 (s u : ℂ) :
    dilation (condition s u 39) = (4:ℂ) • condition s u 39 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

def Dv2_39 (a r : ℂ) (z : V) : ℂ :=
      (((((4*z 0*z 13 +
      4*a*z 1*z 13) +
      ((8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      ((-4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 14 +
      z 2*z 16))) +
      ((-10*a^(2:ℕ)*z 3*z 3 +
      ((12*a^(3:ℕ)*r+4*a^(3:ℕ))/(r)*z 3*z 4 +
      (8*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 3*z 7)) +
      (2*a*z 3*z 10 +
      ((-24*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 3*z 11 +
      -30*a^(2:ℕ)*z 3*z 12)))) +
      (((6*a*z 3*z 14 +
      (-2*a*z 3*z 15 +
      (-3*a^(2:ℕ)-3*r)/(a)*z 3*z 16)) +
      ((10*a^(4:ℕ))/(r)*z 4*z 4 +
      (12*a^(2:ℕ)*z 4*z 6 +
      (8*a^(3:ℕ))/(r)*z 4*z 7))) +
      (((12*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 4*z 10 +
      ((-4*a^(3:ℕ))/(r)*z 4*z 11 +
      (-2*a^(2:ℕ))/(r)*z 4*z 14)) +
      ((-2*a^(2:ℕ))/(r)*z 4*z 15 +
      ((-a^(2:ℕ)-r)/(r)*z 4*z 16 +
      2*a*z 5*z 13))))) +
      ((((6*z 6*z 6 +
      (8*a*z 6*z 7 +
      12*z 6*z 10)) +
      (14*a*z 6*z 11 +
      (-6*a*z 6*z 12 +
      -2*z 6*z 14))) +
      ((12*z 6*z 15 +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 16 +
      (2*a^(2:ℕ))/(r)*z 7*z 7)) +
      (12*a*z 7*z 10 +
      ((-12*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 7*z 11 +
      (-8*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 7*z 12)))) +
      (((4*a*z 7*z 14 +
      (-4*a*z 7*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a)*z 7*z 16)) +
      (4*z 9*z 13 +
      (2*z 10*z 10 +
      6*a*z 10*z 11))) +
      ((-10*a*z 10*z 12 +
      (-4*z 10*z 14 +
      8*z 10*z 15)) +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10*z 16 +
      ((-4*a^(2:ℕ))/(r)*z 11*z 11 +
      (2*a^(2:ℕ))/(r)*z 11*z 12))))))

theorem readDv2_39 (z : V) :
    quad a z (spatial (metric s u) 2 (condition s u 39)) =
      Dv2_39 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade39 _ _),shift_eq c.spec]
  simp only [readH39 c hr,H39,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL39 c hr]
  simp only [HL39,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,
    show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_b,dir_q,dir_t]
  simp only [readY2_3 c hr,readY2_4 c hr,readY2_6 (r := r),readY2_7 c hr,
    readE2_1 c hr,readE2_2 c hr,readE2_3 c hr,readE2_5 c hr,
    readT2_0 c hr,readT2_1 c hr,
    readS2_0 c hr,readS2_1 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr,readS2_15 c hr,readS2_16 c hr]
  simp [Dv2_39,rate,
    Y2_3,Y2_4,Y2_6,Y2_7,
    E2_1,E2_2,E2_3,E2_5,
    T2_0,T2_1,
    S2_0,S2_1,S2_2,S2_3,S2_4,S2_5,S2_6,S2_7,S2_8,S2_9,S2_10,S2_11,S2_12,S2_13,S2_14,S2_15,S2_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
