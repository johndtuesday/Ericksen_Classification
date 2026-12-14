import AppendixJ.ExactDomain
import AppendixJ.MinusSpeed2
import AppendixJ.NormalEnd

/-! Transverse velocity in direction 2 at the exceptional angle. -/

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

def S2_0 (_a _r : ℂ) (z : V) : ℂ :=
      z 10

theorem readS2_0 (z : V) :
    Quadratic.shift s u a 2 z 0 =
      S2_0 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_0]
  try simp [rate]

def S2_1 (_a _r : ℂ) (z : V) : ℂ :=
      z 11

theorem readS2_1 (z : V) :
    Quadratic.shift s u a 2 z 1 =
      S2_1 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_1]
  try simp [rate]

def S2_2 (_a _r : ℂ) (_z : V) : ℂ :=
      0

theorem readS2_2 (z : V) :
    Quadratic.shift s u a 2 z 2 =
      S2_2 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_2]
  try simp [rate]

def S2_3 (a _r : ℂ) (z : V) : ℂ :=
      (a^(2:ℕ)+1)/(a)*z 8

theorem readS2_3 (z : V) :
    Quadratic.shift s u a 2 z 3 =
      S2_3 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_3]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_4 (a r : ℂ) (z : V) : ℂ :=
      (r)/(a^(2:ℕ))*z 13

theorem readS2_4 (z : V) :
    Quadratic.shift s u a 2 z 4 =
      S2_4 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_4]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_5 (_a _r : ℂ) (z : V) : ℂ :=
      z 12

theorem readS2_5 (z : V) :
    Quadratic.shift s u a 2 z 5 =
      S2_5 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_5]
  try simp [rate]

def S2_6 (_a _r : ℂ) (z : V) : ℂ :=
      z 13

theorem readS2_6 (z : V) :
    Quadratic.shift s u a 2 z 6 =
      S2_6 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_6]
  try simp [rate]

def S2_7 (a _r : ℂ) (z : V) : ℂ :=
      (-a^(2:ℕ)-1)*z 5

theorem readS2_7 (z : V) :
    Quadratic.shift s u a 2 z 7 =
      S2_7 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_7]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_8 (_a _r : ℂ) (z : V) : ℂ :=
      z 14

theorem readS2_8 (z : V) :
    Quadratic.shift s u a 2 z 8 =
      S2_8 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_8]
  try simp [rate]

def S2_9 (_a _r : ℂ) (z : V) : ℂ :=
      z 15

theorem readS2_9 (z : V) :
    Quadratic.shift s u a 2 z 9 =
      S2_9 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_9]
  try simp [rate]

def S2_10 (a _r : ℂ) (z : V) : ℂ :=
      ((-a^(2:ℕ)-1)*z 8 +
      -z 13)

theorem readS2_10 (z : V) :
    Quadratic.shift s u a 2 z 10 =
      S2_10 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_10]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_11 (a r : ℂ) (z : V) : ℂ :=
      ((a^(2:ℕ)+1)*z 5 +
      (-r)/(a)*z 13)

theorem readS2_11 (z : V) :
    Quadratic.shift s u a 2 z 11 =
      S2_11 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_11]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_12 (a r : ℂ) (z : V) : ℂ :=
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(3:ℕ))*z 13

theorem readS2_12 (z : V) :
    Quadratic.shift s u a 2 z 12 =
      S2_12 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_12]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_13 (_a _r : ℂ) (z : V) : ℂ :=
      z 16

theorem readS2_13 (z : V) :
    Quadratic.shift s u a 2 z 13 =
      S2_13 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_13]
  try simp [rate]

def S2_14 (a r : ℂ) (z : V) : ℂ :=
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 13

theorem readS2_14 (z : V) :
    Quadratic.shift s u a 2 z 14 =
      S2_14 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_14]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_15 (a r : ℂ) (z : V) : ℂ :=
      ((-3*a^(3:ℕ)-3*a)*z 5 +
      ((-a^(2:ℕ)-1)*z 8 +
      (a^(4:ℕ)+7*a^(2:ℕ)*r-a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13))

theorem readS2_15 (z : V) :
    Quadratic.shift s u a 2 z 15 =
      S2_15 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_15]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S2_16 (a _r : ℂ) (z : V) : ℂ :=
      (-4*a^(2:ℕ)-4)*z 13

theorem readS2_16 (z : V) :
    Quadratic.shift s u a 2 z 16 =
      S2_16 a r z := by
  rw [speed2_eq c,hr]
  simp only [speed2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S2_16]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
