import AppendixJ.SweepArray

namespace Ericksen.AppendixJ.Sweep
open Polynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

def raise (p : Coeff) : ℕ → Coeff
  | 0 => [1]
  | n+1 => times (raise p n) p

def substitute (g : Coeff) : Coeff → Coeff
  | [] => []
  | c::f => plus [c] (times g (substitute g f))

theorem raise_value (x : ℝ) (p : Coeff) (n : ℕ) :
    value x (raise p n) = (value x p)^n := by
  induction n with
  | zero => simp [raise,value]
  | succ n ih => rw [raise,times_value,ih,pow_succ]

theorem substitute_value (x : ℝ) (g f : Coeff) :
    value x (substitute g f) = value (value x g) f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [substitute,plus_value,times_value,ih]
    simp only [value,mul_zero,add_zero]

def factor : Coeff :=
  [7774704,54422928,185016960,402603696,621317880,713135304,622364082,
   415719816,211434350,80554926,22332041,4298604,532338,37081,1078]

theorem shifted_value (y : ℝ) : value y factor = Jet.shifted y := by
  simp only [Jet.shifted,chamberValue,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change value y factor = ((7774704 : ℤ) : ℝ)*1^0*y^0 + (((54422928 : ℤ) : ℝ)*1^0*y^1 + (((185016960 : ℤ) : ℝ)*1^0*y^2 + (((402603696 : ℤ) : ℝ)*1^0*y^3 + (((621317880 : ℤ) : ℝ)*1^0*y^4 + (((713135304 : ℤ) : ℝ)*1^0*y^5 + (((622364082 : ℤ) : ℝ)*1^0*y^6 + (((415719816 : ℤ) : ℝ)*1^0*y^7 + (((211434350 : ℤ) : ℝ)*1^0*y^8 + (((80554926 : ℤ) : ℝ)*1^0*y^9 + (((22332041 : ℤ) : ℝ)*1^0*y^10 + (((4298604 : ℤ) : ℝ)*1^0*y^11 + (((532338 : ℤ) : ℝ)*1^0*y^12 + (((37081 : ℤ) : ℝ)*1^0*y^13 + (((1078 : ℤ) : ℝ)*1^0*y^14 + ((0 : ℝ))))))))))))))))
  norm_num [factor,value]
  ring

def answer : Coeff :=
  times (times (times [-103079215104] (raise [0,1] 12)) (raise [1,1] 16))
    (substitute [-1,1] factor)

theorem terminal : agreesWith (pivots (Fin.last 14)) answer := by decide +kernel

theorem answer_value (u : ℝ) : value u (pivots (Fin.last 14)) =
    -103079215104*u^12*(u+1)^16*Jet.shifted (u-1) := by
  rw [agrees_value _ _ _ terminal,answer,times_value,times_value,times_value,
    raise_value,raise_value,substitute_value,shifted_value]
  norm_num [value,sub_eq_add_neg,add_comm]

end
end Ericksen.AppendixJ.Sweep
