import AppendixJ.RadixForm
import AppendixJ.BalanceChamber

namespace Ericksen.AppendixJ.Radix
open Finset Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Undo the reciprocal in the positive chamber polynomial. All
exponents and signed coefficients are read from the existing table. -/
def stretch : Form := .add (.c 1) (.mul .h (.sub .u (.c 1)))

def term (i : Fin 132) : Form :=
  .mul (.mul (.mul (.c (ordinaryCoeff i).natAbs)
    (.pow (.sub (.c 1) stretch) (ordinaryExponent i).1))
    (.pow (.sub .u (.c 1)) (ordinaryExponent i).2))
    (.pow stretch (12-(ordinaryExponent i).1))

def factor : Form :=
  .mul (.mul (.mul (.mul (.mul (.opp (.c 8053063680)) (.pow .h 12)) (.pow .u 6))
    (.pow (.sub .h (.c 1)) 17)) (.pow stretch 6))
    (.add (.mul .h .u) (.c 1))

theorem costs : ∀ i, (term i).mass ≤ 2^72 ∧ (term i).degree ≤ 12 := by
  decide +kernel

theorem factor_cost : factor.mass ≤ 2^62 ∧ factor.degree ≤ 36 := by
  decide +kernel

def answer (x y : ℝ) : ℝ :=
  Form.read x y factor * ∑ i, Form.read x y (term i)

theorem homogeneous (x y : ℝ) :
    ∑ i, Form.read x y (term i) = Balance.poly (1+x*(y-1)) y := by
  apply sum_congr rfl
  intro i _
  have c : (((ordinaryCoeff i).natAbs : ℕ) : ℝ) = (ordinaryCoeff i : ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (ordinary_positive i)]
  simp only [term,Form.read,stretch,Nat.cast_one,c]

theorem formula (x y : ℝ) :
    answer x y = -8053063680*x^12*y^6*(x-1)^17*(1+x*(y-1))^6*(x*y+1)*
      Balance.poly (1+x*(y-1)) y := by
  rw [answer,homogeneous]
  norm_num [factor,stretch,Form.read]

theorem rhs_bound : Bound answer (2^144) 48 := by
  have t := Bound.sum univ (fun i x y => Form.read x y (term i))
    (fun i _ => (term i).bound.weaken (costs i).1 (costs i).2)
  rw [card_univ,Fintype.card_fin] at t
  exact ((factor.bound.weaken factor_cost.1 factor_cost.2).mul t).weaken
    (by decide +kernel) (by decide)

def accumulate : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f 0 + accumulate (f ∘ Fin.succ)

theorem sum_eq {n : ℕ} (f : Fin n → ℤ) : accumulate f = ∑ i, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate,ih,Fin.sum_univ_succ]
    rfl

def rhs : ℤ := Form.read base outer factor *
  accumulate (fun i => Form.read base outer (term i))

theorem rhs_real : (rhs : ℝ) = answer base outer := by
  rw [rhs,answer,sum_eq,Int.cast_mul,Int.cast_sum]
  exact congrArg₂ (· * ·) (Form.cast _ _ _) (sum_congr rfl fun i _ => Form.cast _ _ _)

end
end Ericksen.AppendixJ.Radix
