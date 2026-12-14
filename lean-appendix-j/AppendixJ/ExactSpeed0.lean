import AppendixJ.ExactDomain
import AppendixJ.MinusSpeed0
import AppendixJ.NormalEnd

/-! Transverse velocity in direction 0 at the exceptional angle. -/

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

def S0_0 (a r : ℂ) (z : V) : ℂ :=
      ((z 0 +
      (2*a*z 1 +
      a*z 5)) +
      (-z 8 +
      (z 9 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13)))

theorem readS0_0 (z : V) :
    Quadratic.shift s u a 0 z 0 =
      S0_0 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_0]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_1 (_a _r : ℂ) (z : V) : ℂ :=
      z 1

theorem readS0_1 (z : V) :
    Quadratic.shift s u a 0 z 1 =
      S0_1 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_1]
  try simp [rate]

def S0_2 (a r : ℂ) (z : V) : ℂ :=
      ((-z 2 +
      (2*a^(2:ℕ)+2*r)/(a)*z 3) +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 10))

theorem readS0_2 (z : V) :
    Quadratic.shift s u a 0 z 2 =
      S0_2 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_2]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_3 (a _r : ℂ) (z : V) : ℂ :=
      (a*z 4 +
      (z 11 +
      z 12))

theorem readS0_3 (z : V) :
    Quadratic.shift s u a 0 z 3 =
      S0_3 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_3]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_4 (a r : ℂ) (z : V) : ℂ :=
      (((-2*r)/(a)*z 3 +
      z 4) +
      ((-2*r)/(a^(2:ℕ))*z 6 +
      (-2*r)/(a^(2:ℕ))*z 10))

theorem readS0_4 (z : V) :
    Quadratic.shift s u a 0 z 4 =
      S0_4 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_4]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_5 (a _r : ℂ) (z : V) : ℂ :=
      (-z 5 +
      (1)/(a)*z 8)

theorem readS0_5 (z : V) :
    Quadratic.shift s u a 0 z 5 =
      S0_5 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_5]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_6 (_a _r : ℂ) (z : V) : ℂ :=
      z 6

theorem readS0_6 (z : V) :
    Quadratic.shift s u a 0 z 6 =
      S0_6 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_6]
  try simp [rate]

def S0_7 (a _r : ℂ) (z : V) : ℂ :=
      ((-z 3 +
      -a*z 4) +
      (-z 7 +
      -z 11))

theorem readS0_7 (z : V) :
    Quadratic.shift s u a 0 z 7 =
      S0_7 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_7]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_8 (a r : ℂ) (z : V) : ℂ :=
      (a*z 5 +
      (-z 8 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13))

theorem readS0_8 (z : V) :
    Quadratic.shift s u a 0 z 8 =
      S0_8 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_8]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_9 (a _r : ℂ) (z : V) : ℂ :=
      (z 0 +
      (-a*z 1 +
      z 9))

theorem readS0_9 (z : V) :
    Quadratic.shift s u a 0 z 9 =
      S0_9 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_9]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_10 (a r : ℂ) (z : V) : ℂ :=
      ((a*z 3 +
      (-a^(2:ℕ)*z 4 +
      2*a*z 11)) +
      ((a*z 12 +
      -z 14) +
      (z 15 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 16)))

theorem readS0_10 (z : V) :
    Quadratic.shift s u a 0 z 10 =
      S0_10 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_10]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_11 (a _r : ℂ) (z : V) : ℂ :=
      (z 3 +
      -a*z 4)

theorem readS0_11 (z : V) :
    Quadratic.shift s u a 0 z 11 =
      S0_11 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_11]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_12 (a _r : ℂ) (z : V) : ℂ :=
      (-2*z 12 +
      (1)/(a)*z 14)

theorem readS0_12 (z : V) :
    Quadratic.shift s u a 0 z 12 =
      S0_12 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_12]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_13 (_a _r : ℂ) (_z : V) : ℂ :=
      0

theorem readS0_13 (z : V) :
    Quadratic.shift s u a 0 z 13 =
      S0_13 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_13]
  try simp [rate]

def S0_14 (a r : ℂ) (z : V) : ℂ :=
      (a*z 12 +
      (-2*z 14 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 16))

theorem readS0_14 (z : V) :
    Quadratic.shift s u a 0 z 14 =
      S0_14 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_14]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_15 (a _r : ℂ) (z : V) : ℂ :=
      ((-2*a*z 3 +
      2*a^(2:ℕ)*z 4) +
      (z 10 +
      -a*z 11))

theorem readS0_15 (z : V) :
    Quadratic.shift s u a 0 z 15 =
      S0_15 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_15]
  try simp [rate,Normal.end00 c.spec (Normal.forcing c.spec a),terminalLin]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S0_16 (_a _r : ℂ) (z : V) : ℂ :=
      -z 16

theorem readS0_16 (z : V) :
    Quadratic.shift s u a 0 z 16 =
      S0_16 a r z := by
  rw [speed0_eq c,hr]
  simp only [speed0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S0_16]
  try simp [rate,Normal.end01 c.spec (Normal.forcing c.spec a),terminalLin]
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
