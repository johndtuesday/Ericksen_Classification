import AppendixJ.AngleSelection
import AppendixJ.IndependentCut

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000

def numerator (s u : ℂ) :=
  C 4 * gm s u * D s u * E3 s u * E4 s u

def denominator (s u : ℂ) :=
  C (9*u^2*(s-1)^2) * X^2 * L s u ^ 2

def squareArg (p : ℂ[X]) := p.comp (X^2)

theorem square_eval (p : ℂ[X]) (a : ℂ) : (squareArg p).eval a = p.eval (a^2) := by
  simp [squareArg,eval_comp]

theorem square_ne {p : ℂ[X]} (n : p ≠ 0) : squareArg p ≠ 0 :=
  fun z => n ((expand_eq_zero (by decide : 0 < 2)).mp z)

variable {s u : ℂ} (h : Simple s u)
include h

theorem Simple.num_ne : numerator s u ≠ 0 := by
  obtain ⟨_,m,_,d,_,_,e,f⟩ := h.shapes
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (C_ne_zero.mpr (by norm_num)) m.nz) d.nz) e.nz) f.nz

theorem Simple.den_ne : denominator s u ≠ 0 := by
  have l := h.shapes.2.2.2.2.2.1.nz
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr
    (by simp [h.u0,sub_ne_zero.mpr h.s1])) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ l)

omit h in
theorem independent_iff {a : ℂ} :
    (squareArg (independent s u)).eval a ≠ 0 ↔
      (common s u).eval (a^2) ≠ 0 ∧ (alt s u).eval (a^2) ≠ 0 := by
  simp [independent,square_eval]

/-- Concrete replacement for the fixed-spectrum input. All polynomial
nonvanishing and the same-root identity are now theorems. -/
def input (h : Simple s u) : FixedAngleInput where
  pivots := squareArg (independent s u)
  numerator := squareArg (numerator s u)
  denominator := squareArg (denominator s u)
  B a := conicB s u (a^2)
  C a := conicC s u (a^2)
  k a := slope s u (a^2)
  pivots_ne := square_ne h.independent_ne
  numerator_ne := square_ne h.num_ne
  denominator_ne := square_ne h.den_ne
  obstruction a an piv _ := by
    have reg : regular s u (a^2) := ⟨pow_ne_zero _ an,(independent_iff.mp piv).1⟩
    obtain ⟨bn,_,_,_,dn,_,ln⟩ := regular_iff.mp reg
    simp only [square_eval,numerator,denominator,eval_mul,eval_C,eval_pow,eval_X]
    exact obstruction h bn dn ln

theorem good_point : ∃ a : ℂ, a ≠ 0 ∧ regular s u (a^2) ∧
    (alt s u).eval (a^2) ≠ 0 ∧ TiltIsolation (input h) a := by
  obtain ⟨a,an,piv,_,iso⟩ := ordinary_point_at_fixed_spectrum (input h)
  obtain ⟨common',alt'⟩ := independent_iff.mp piv
  exact ⟨a,an,⟨pow_ne_zero _ an,common'⟩,alt',iso⟩

end
end Ericksen.AppendixJ.Angle
