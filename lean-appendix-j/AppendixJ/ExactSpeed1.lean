import AppendixJ.ExactDomain
import AppendixJ.MinusSpeed1
import AppendixJ.NormalEnd

/-! Transverse velocity in direction 1 at the exceptional angle. -/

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

def S1_0 (a _r : ℂ) (z : V) : ℂ :=
      -a*z 0

theorem readS1_0 (z : V) :
    Quadratic.shift s u a 1 z 0 =
      S1_0 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_0]
  try simp [rate]

def S1_1 (a _r : ℂ) (z : V) : ℂ :=
      (a*z 1 +
      z 9)

theorem readS1_1 (z : V) :
    Quadratic.shift s u a 1 z 1 =
      S1_1 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_1]
  try simp [rate]

def S1_2 (a r : ℂ) (z : V) : ℂ :=
      ((a*z 2 +
      (2*a^(3:ℕ)+2*a*r)/(r)*z 4) +
      ((2*a^(2:ℕ)+2*r)/(r)*z 7 +
      (2*a^(2:ℕ)+2*r)/(r)*z 11))

theorem readS1_2 (z : V) :
    Quadratic.shift s u a 1 z 2 =
      S1_2 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_2]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_3 (a _r : ℂ) (z : V) : ℂ :=
      ((a*z 3 +
      z 6) +
      (a*z 7 +
      z 10))

theorem readS1_3 (z : V) :
    Quadratic.shift s u a 1 z 3 =
      S1_3 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_3]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_4 (a _r : ℂ) (z : V) : ℂ :=
      -a*z 4

theorem readS1_4 (z : V) :
    Quadratic.shift s u a 1 z 4 =
      S1_4 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_4]
  try simp [rate]

def S1_5 (a r : ℂ) (z : V) : ℂ :=
      (a*z 5 +
      (-z 8 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13))

theorem readS1_5 (z : V) :
    Quadratic.shift s u a 1 z 5 =
      S1_5 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_5]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_6 (a r : ℂ) (z : V) : ℂ :=
      (((2*a^(3:ℕ))/(r)*z 4 +
      -a*z 6) +
      ((2*a^(2:ℕ))/(r)*z 7 +
      (2*a^(2:ℕ))/(r)*z 11))

theorem readS1_6 (z : V) :
    Quadratic.shift s u a 1 z 6 =
      S1_6 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_6]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_7 (_a _r : ℂ) (z : V) : ℂ :=
      (-z 6 +
      (-z 10 +
      z 14))

theorem readS1_7 (z : V) :
    Quadratic.shift s u a 1 z 7 =
      S1_7 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_7]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_8 (a _r : ℂ) (z : V) : ℂ :=
      (-a^(2:ℕ)*z 5 +
      a*z 8)

theorem readS1_8 (z : V) :
    Quadratic.shift s u a 1 z 8 =
      S1_8 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_8]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_9 (a r : ℂ) (z : V) : ℂ :=
      ((-a*z 0 +
      (-3*a^(2:ℕ)*z 1 +
      -3*a^(2:ℕ)*z 5)) +
      (3*a*z 8 +
      (-3*a*z 9 +
      (-a^(2:ℕ)-r)/(a)*z 13)))

theorem readS1_9 (z : V) :
    Quadratic.shift s u a 1 z 9 =
      S1_9 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_9]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_10 (a r : ℂ) (z : V) : ℂ :=
      ((-2*a^(2:ℕ)*z 3 +
      ((-2*a^(3:ℕ))/(r)*z 4 +
      -a*z 6)) +
      ((-a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 7 +
      (-2*a*z 10 +
      (-2*a^(2:ℕ))/(r)*z 11)))

theorem readS1_10 (z : V) :
    Quadratic.shift s u a 1 z 10 =
      S1_10 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_10]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_11 (a _r : ℂ) (z : V) : ℂ :=
      ((z 6 +
      -a*z 7) +
      (2*a*z 11 +
      z 15))

theorem readS1_11 (z : V) :
    Quadratic.shift s u a 1 z 11 =
      S1_11 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_11]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_12 (a r : ℂ) (z : V) : ℂ :=
      (2*a*z 12 +
      (-z 14 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 16))

theorem readS1_12 (z : V) :
    Quadratic.shift s u a 1 z 12 =
      S1_12 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_12]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_13 (_a _r : ℂ) (_z : V) : ℂ :=
      0

theorem readS1_13 (z : V) :
    Quadratic.shift s u a 1 z 13 =
      S1_13 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_13]
  try simp [rate]

def S1_14 (a _r : ℂ) (z : V) : ℂ :=
      (-a^(2:ℕ)*z 12 +
      2*a*z 14)

theorem readS1_14 (z : V) :
    Quadratic.shift s u a 1 z 14 =
      S1_14 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_14]
  try simp [rate]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_15 (a r : ℂ) (z : V) : ℂ :=
      (((2*a^(2:ℕ)*z 3 +
      (2*a^(3:ℕ))/(r)*z 4) +
      ((2*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 7 +
      3*a*z 10)) +
      (((-9*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 11 +
      -7*a^(2:ℕ)*z 12) +
      (5*a*z 14 +
      (-4*a*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a)*z 16))))

theorem readS1_15 (z : V) :
    Quadratic.shift s u a 1 z 15 =
      S1_15 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_15]
  try simp [rate,Normal.end10 c.spec (Normal.forcing c.spec a),terminalLin]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

def S1_16 (a _r : ℂ) (z : V) : ℂ :=
      a*z 16

theorem readS1_16 (z : V) :
    Quadratic.shift s u a 1 z 16 =
      S1_16 a r z := by
  rw [speed1_eq c,hr]
  simp only [speed1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_two,S1_16]
  try simp [rate,Normal.end11 c.spec (Normal.forcing c.spec a),terminalLin]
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
