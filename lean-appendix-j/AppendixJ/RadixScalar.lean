import AppendixJ.RadixForm

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Evaluation at real parameters, embedded in the field of the center. -/
def val (h u : ℝ) (t : Form) : ℂ := (Form.read h u t : ℝ)

variable (h u : ℝ)
@[simp] theorem val_nat (n : ℕ) : val h u (.c n) = n := by simp [val,Form.read]
@[simp] theorem val_h : val h u .h = h := by simp [val,Form.read]
@[simp] theorem val_u : val h u .u = u := by simp [val,Form.read]
@[simp] theorem val_add (x y : Form) :
    val h u (.add x y) = val h u x + val h u y := by simp [val,Form.read]
@[simp] theorem val_sub (x y : Form) :
    val h u (.sub x y) = val h u x - val h u y := by simp [val,Form.read]
@[simp] theorem val_neg (x : Form) : val h u (.opp x) = -val h u x := by simp [val,Form.read]
@[simp] theorem val_mul (x y : Form) :
    val h u (.mul x y) = val h u x * val h u y := by simp [val,Form.read]
@[simp] theorem val_pow (x : Form) (n : ℕ) :
    val h u (.pow x n) = val h u x ^ n := by simp [val,Form.read]

/-- Four coefficients in the quotient by the two square relations.
Independence after evaluation at particular roots is never assumed. -/
structure Four where
  a : Form
  b : Form
  c : Form
  e : Form

def read4 (v w : ℂ) (x : Four) : ℂ :=
  val h u x.a + val h u x.b * v + val h u x.c * w + val h u x.e * (v*w)

def inject (x : Form) : Four := ⟨x,.c 0,.c 0,.c 0⟩
def plus (p q : Four) : Four :=
  ⟨.add p.a q.a,.add p.b q.b,.add p.c q.c,.add p.e q.e⟩
def minus (p q : Four) : Four :=
  ⟨.sub p.a q.a,.sub p.b q.b,.sub p.c q.c,.sub p.e q.e⟩
def times (x : Form) (p : Four) : Four :=
  ⟨.mul x p.a,.mul x p.b,.mul x p.c,.mul x p.e⟩

variable (v w : ℂ)
theorem read_inject (x : Form) : read4 h u v w (inject x) = val h u x := by simp [read4,inject]
theorem read_plus (p q) : read4 h u v w (plus p q) = read4 h u v w p + read4 h u v w q := by
  simp [read4,plus]; ring
theorem read_minus (p q) : read4 h u v w (minus p q) = read4 h u v w p - read4 h u v w q := by
  simp [read4,minus]; ring
theorem read_times (x p) : read4 h u v w (times x p) = val h u x * read4 h u v w p := by
  simp [read4,times]; ring

def turnV (p : Four) : Four :=
  let z := Form.sub .h (.c 1)
  ⟨.mul z p.b,p.a,.mul z p.e,p.c⟩
def turnW (p : Four) : Four :=
  let z := Form.opp .h
  ⟨.mul z p.c,.mul z p.e,p.a,p.b⟩

theorem read_v (hv : v^2 = (h:ℂ)-1) (p) :
    read4 h u v w (turnV p) = v * read4 h u v w p := by
  simp [read4,turnV,← hv]; ring
theorem read_w (hw : w^2 = -(h:ℂ)) (p) :
    read4 h u v w (turnW p) = w * read4 h u v w p := by
  simp [read4,turnW,← hw]; ring

end
end Ericksen.AppendixJ.Radix
