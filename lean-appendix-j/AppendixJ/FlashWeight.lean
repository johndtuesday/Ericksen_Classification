import AppendixJ.AxialDirection
import AppendixJ.AxialPaths
import AppendixJ.NormalEuler

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Coefficients at a collision. Clear only powers of one fixed
nonzero number. This keeps the parameter complex throughout. -/
structure Regular (a : ℂ) : Prop where
  nz : a ≠ 0
  gap : a^2-1 ≠ 0

def base : Form := .mul (.mul (.c 4) (.pow .h 4)) (.sub (.pow .h 2) (.c 1))

theorem unit {a : ℂ} (h : Regular a) : base.read a 0 ≠ 0 := by
  simp only [base,Form.read,Nat.cast_ofNat,Nat.cast_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz)) h.gap

structure Ratio where
  num : Form
  exp : ℕ

def Ratio.read (a : ℂ) (w : Ratio) : ℂ := w.num.read a 0 / base.read a 0 ^ w.exp
def Ratio.neg (p : Ratio) : Ratio := ⟨.opp p.num,p.exp⟩
def Ratio.mul (p q : Ratio) : Ratio := ⟨.mul p.num q.num,p.exp+q.exp⟩
def raiseTo (w : Ratio) (n : ℕ) : Form :=
  if w.exp == n then w.num else .mul w.num (.pow base (n-w.exp))
def Ratio.add (p q : Ratio) : Ratio :=
  let d := max p.exp q.exp
  ⟨.add (raiseTo p d) (raiseTo q d), d⟩

theorem Ratio.neg_read (a : ℂ) (p : Ratio) : p.neg.read a = -p.read a := by
  simp [read,neg,Form.read,neg_div]
theorem Ratio.mul_read (a : ℂ) (p q : Ratio) :
    (p.mul q).read a = p.read a*q.read a := by simp [read,mul,Form.read,pow_add,div_mul_div_comm]
theorem raise_read {a : ℂ} (h : Regular a) (p : Ratio) (n : ℕ) (le : p.exp ≤ n) :
    (raiseTo p n).read a 0 / base.read a 0 ^ n = p.read a := by
  by_cases b : p.exp = n
  · simp [raiseTo,Ratio.read,b]
  simp only [raiseTo,beq_iff_eq,b,↓reduceIte,Form.read,Ratio.read]
  have e : base.read a 0 ^ n = base.read a 0 ^ p.exp * base.read a 0 ^ (n-p.exp) :=
    by rw [← pow_add,Nat.add_sub_of_le le]
  rw [e,mul_div_mul_right _ _ (pow_ne_zero _ (unit h))]
theorem Ratio.add_read {a : ℂ} (h : Regular a) (p q : Ratio) :
    (p.add q).read a = p.read a+q.read a := by
  change ( (raiseTo p _).read a 0 + (raiseTo q _).read a 0 ) /
    base.read a 0 ^ (max p.exp q.exp) = _
  rw [add_div,raise_read h p _ (le_max_left _ _),raise_read h q _ (le_max_right _ _)]

def zeroTest (p : Form) : Bool :=
  decide (p.mass < (2^192 : ℕ)) && decide (p.degree < 256) &&
    decide (p.read (2^192 : ℤ) ((2^192 : ℤ)^256) = 0)

theorem checked {p : Form} (z : zeroTest p = true) (a : ℂ) : p.read a 0 = 0 := by
  have iz (x : ℝ) : p.read x 0 = 0 := by
    simp only [zeroTest,Bool.and_eq_true,decide_eq_true_eq] at z
    apply p.bound.unique (2^192) 256 _ z.1.2 _ x 0
    · simpa using z.1.1
    · rw [← Form.cast,z.2,Int.cast_zero]
  have eq : p.read (Polynomial.X : Polynomial ℝ) 0 = 0 := by
    apply Polynomial.funext
    intro x
    change Polynomial.evalRingHom x _ = Polynomial.evalRingHom x _
    rw [Axial.substitute,Polynomial.coe_evalRingHom,Polynomial.eval_X,iz,Polynomial.eval_zero]
  have q := congrArg (Polynomial.aeval a : Polynomial ℝ →ₐ[ℝ] ℂ) eq
  rw [map_zero] at q
  simpa using (Axial.substitute (Polynomial.aeval a : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom p Polynomial.X).symm.trans
    (by simpa using q)

end
end Ericksen.AppendixJ.Collision

