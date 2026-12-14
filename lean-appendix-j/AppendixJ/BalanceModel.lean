import AppendixJ.BalanceSum
import AppendixJ.BalanceCombination
import AppendixJ.BalanceNormalization

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open Polar
local notation "W" => Fin 6 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ} (c : Spectrum s u m p) (h : Domain m p a)
include c h

theorem column_zero (i : Fin 5) :
    pairing (proposed s u a) (chartTable m p a i) = 0 := by
  have e := change m (s-u) a
  rw [c.left,c.right,← c.ratio] at e
  have act (l : ℂ) (v : W) :
      pairing (l • v) (chartTable m p a i) =
        l*pairing v (chartTable m p a i) := by
    simp only [pairing_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  apply mul_left_cancel₀ h.hm
  rw [mul_zero,← act,e,act,cancel _ _ _ h.hm h.ha h.minus,mul_zero]

theorem all_directions (y : F) :
    pairing (proposed s u a) (predicted m p a y) = 0 := by
  simp only [predicted,map_sum,map_smul,column_zero c h,smul_zero,Finset.sum_const_zero]

/-- Applies to any six equations with these four binary coefficients.
No input about quadratic cancellation is needed for this implication. -/
theorem cubic (R : Readings) (he : ∀ i, R.binary i = binary m p a i) :
    let z := R.total (proposed s u a)
    let b := Angle.conicB s u (a^2)
    let q := Angle.conicC s u (a^2)
    let D := (Angle.D s u).eval (a^2)
    a^2*D^2 * z.amplitude b q = kappa s u a * (u*(s-1)*a^2*(Angle.L s u).eval (a^2)) ∧
    a^2*D^2 * z.last b q = kappa s u a * Angle.N s u (a^2) := by
  have hd : (Angle.D s u).eval (a^2) ≠ 0 :=
    (mul_ne_zero_iff.mp ((c.lead a).symm ▸ mul_ne_zero (pow_ne_zero 2 c.distinct) h.lead :
      3*(Angle.D s u).eval (a^2) ≠ 0)).2
  have hu : u ≠ 0 := fun e => h.jp (by rw [c.p1,e,zero_mul])
  have h0 : pairing (proposed s u a) (column0 m p a) = 0 := column_zero c h 0
  obtain ⟨e,f⟩ := combine h _ h0 R he
  obtain ⟨r,t⟩ := c.lift h
  obtain ⟨b,q⟩ := c.base h
  dsimp only
  rw [b,q,e,f,r,t,← b,← q]
  exact finish a _ _ _ _ _ _ _ _ (s-1) ((Angle.gm s u).eval (a^2)) _ hd hu h.ha
    (balance_formula s u (a^2)) (gain_identity c h)

/-- The explicit tables, independently of any contact with the
coframe. In particular the two numerical identities concern exactly
the same six multipliers that cancel the five products. -/
def model (m p a : ℂ) : Readings where
  square := predicted m p a
  cube x t i := (binary m p a i).value x t

omit c h in
theorem model_binary (m p a : ℂ) (i : Fin 6) :
    (model m p a).binary i = binary m p a i := recover _

theorem model_cubic :
    let z := (model m p a).total (proposed s u a)
    let b := Angle.conicB s u (a^2)
    let q := Angle.conicC s u (a^2)
    let D := (Angle.D s u).eval (a^2)
    a^2*D^2 * z.amplitude b q = kappa s u a * (u*(s-1)*a^2*(Angle.L s u).eval (a^2)) ∧
    a^2*D^2 * z.last b q = kappa s u a * Angle.N s u (a^2) :=
  cubic c h _ (model_binary m p a)

end
end Ericksen.AppendixJ.Balance
