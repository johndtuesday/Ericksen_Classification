import AppendixJ.RadixScalar

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Polynomial on the progression obtained by multiplying
f(−1/u,u) by u to the degree of f in its first variable. -/
def rev : Form → Form
  | .h => .opp (.c 1)
  | .u => .u
  | .c n => .c n
  | .opp p => .opp (rev p)
  | .add p q => .add (.mul (rev p) (.pow .u (max p.degree q.degree - p.degree)))
    (.mul (rev q) (.pow .u (max p.degree q.degree - q.degree)))
  | .sub p q => .sub (.mul (rev p) (.pow .u (max p.degree q.degree - p.degree)))
    (.mul (rev q) (.pow .u (max p.degree q.degree - q.degree)))
  | .mul p q => .mul (rev p) (rev q)
  | .pow p n => .pow (rev p) n

theorem reverse_value {h u : ℝ} (e : h*u = -1) (p : Form) :
    val h u (rev p) = val h u p * (u:ℂ)^p.degree := by
  have shift (x : ℂ) (m n : ℕ) (l : m ≤ n) :
      x*(u:ℂ)^m * (u:ℂ)^(n-m) = x*(u:ℂ)^n := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le l]
  induction p with
  | h => simp [rev,Form.degree,← Complex.ofReal_mul,e]
  | u | c => simp [rev,Form.degree]
  | opp p ih => simp [rev,Form.degree,ih]
  | add p q ih jh =>
    simp only [rev,val_add,val_mul,val_pow,val_u,Form.degree,ih,jh,
      shift _ _ _ (le_max_left _ _),shift _ _ _ (le_max_right _ _),add_mul]
  | sub p q ih jh =>
    simp only [rev,val_sub,val_mul,val_pow,val_u,Form.degree,ih,jh,
      shift _ _ _ (le_max_left _ _),shift _ _ _ (le_max_right _ _),sub_mul]
  | mul p q ih jh => simp only [rev,val_mul,Form.degree,ih,jh,pow_add]; ring
  | pow p n ih => simp [rev,Form.degree,ih,mul_pow,pow_mul]

def quiet (p : Form) : Bool :=
  decide (p.mass < base.natAbs) && decide (p.degree < 64) && decide (Form.read base outer p = 0)

theorem quiet_zero {p : Form} (q : quiet p = true) (h u : ℝ) : val h u p = 0 := by
  simp only [quiet,Bool.and_eq_true,decide_eq_true_eq] at q
  have z : Form.read (base:ℝ) (↑(base^64) : ℝ) p = 0 := by
    rw [← Form.cast]
    exact (congrArg (fun z : ℤ => (z:ℝ)) q.2).trans Int.cast_zero
  unfold val
  exact_mod_cast p.bound.unique base 64 q.1.1 q.1.2 z h u

def vanishes (f : Form → Bool) (x : Four) : Bool :=
  f x.a && f x.b && f x.c && f x.e

theorem test_zero {f : Form → Bool} {h u : ℝ}
    (take : ∀ p, f p = true → val h u p = 0)
    {x : Four} (q : vanishes f x = true) (v w : ℂ) : read4 h u v w x = 0 := by
  simp only [vanishes,Bool.and_eq_true] at q
  simp [read4,take _ q.1.1.1,take _ q.1.1.2,take _ q.1.2,take _ q.2]

/-- Avoid forming the homogenized tree during integer reduction.
On this curve the first degree becomes zero, so one radix place
per power of the second variable suffices. -/
def reverseSample : Form → ℤ
  | .h => -1
  | .u => base
  | .c n => n
  | .opp p => -reverseSample p
  | .add p q => reverseSample p * base^(max p.degree q.degree - p.degree) +
    reverseSample q * base^(max p.degree q.degree - q.degree)
  | .sub p q => reverseSample p * base^(max p.degree q.degree - p.degree) -
    reverseSample q * base^(max p.degree q.degree - q.degree)
  | .mul p q => reverseSample p * reverseSample q
  | .pow p n => reverseSample p ^ n

theorem reverse_sample (p : Form) :
    Form.read base base (rev p) = reverseSample p := by
  induction p <;> simp [rev,Form.read,reverseSample, *]

theorem reverse_mass (p : Form) : (rev p).mass = p.mass := by
  induction p <;> simp [rev,Form.mass, *]

theorem reverse_degree (p : Form) : (rev p).degree = 0 := by
  induction p <;> simp [rev,Form.degree, *]

def quietRev (p : Form) : Bool :=
  decide (p.mass < base.natAbs) && decide (reverseSample p = 0)

theorem take_rev {h u : ℝ} (hu : (u:ℂ) ≠ 0) (e : h*u = -1) (p : Form)
    (q : quietRev p = true) : val h u p = 0 := by
  simp only [quietRev,Bool.and_eq_true,decide_eq_true_eq] at q
  have z : Form.read (base:ℝ) (↑(base^1) : ℝ) (rev p) = 0 := by
    rw [pow_one,← Form.cast,reverse_sample,q.2,Int.cast_zero]
  have w : val h u (rev p) = 0 := by
    unfold val
    exact_mod_cast (rev p).bound.unique base 1 ((reverse_mass p).symm ▸ q.1)
      (by rw [reverse_degree]; decide) z h u
  rw [reverse_value e] at w
  exact (mul_eq_zero.mp w).resolve_right (pow_ne_zero _ hu)

end
end Ericksen.AppendixJ.Radix
