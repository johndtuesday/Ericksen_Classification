import AppendixJ.FlashSampling
import AppendixJ.FlashCuts

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Axial (Y Q)
open Polar (sample sample_X sample_add degree_zero)
theorem first_add (p : Q) (u v : Y) :
    sample 1 (u+v) p = sample 1 u p + sample 1 v p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [Polar.sample,Polar.ray]
  | add p q hp hq => simp only [sample_add,hp,hq]; ring
  | mul_X p i _ => simp only [sample_X,degree_zero,Pi.add_apply,add_mul]

/-- Every term of degree two uses at most two of three blocks of variables. -/
theorem rebuild (p : Q) (u v w : Y) :
    sample 2 (u+v+w) p = sample 2 (u+v) p + sample 2 (u+w) p + sample 2 (v+w) p -
      sample 2 u p - sample 2 v p - sample 2 w p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [Polar.sample,Polar.ray]
  | add p q hp hq => simp only [sample_add,hp,hq]; ring
  | mul_X p i _ => simp only [sample_X,first_add,Pi.add_apply]; ring

theorem split_y (y : Y) : block0 y + block1 y + block2 y = y := by
  ext i
  fin_cases i <;> simp [block0,block1,block2]

abbrev expected (a : ℂ) (y : Y) := Axial.read a (Axial.monomial y) Axial.source298.quadratic
theorem rebuild_target (a : ℂ) (y : Y) :
    expected a y = expected a (block0 y + block1 y) + expected a (block0 y + block2 y) +
      expected a (block1 y + block2 y) - expected a (block0 y) - expected a (block1 y) -
      expected a (block2 y) := by
  norm_num [expected,Axial.source298,Axial.read,Axial.monomial,Minus.Sparse.mon,Fin.ofNat',
    block0,block1,block2]
  rfl

theorem recover_all (expected : ℂ → Y → ℂ)
    (combine : ∀ (a : ℂ) (y : Y),
      expected a y = expected a (block0 y + block1 y) + expected a (block0 y + block2 y) +
        expected a (block1 y + block2 y) - expected a (block0 y) - expected a (block1 y) -
        expected a (block2 y)) (a : ℂ) (p : Q)
    (ab : ∀ y, sample 2 (block0 y + block1 y) p = expected a (block0 y + block1 y))
    (ac : ∀ y, sample 2 (block0 y + block2 y) p = expected a (block0 y + block2 y))
    (bc : ∀ y, sample 2 (block1 y + block2 y) p = expected a (block1 y + block2 y)) (y : Y) :
    sample 2 y p = expected a y := by
  have A : block0 (block0 y) + block1 (block0 y) = block0 y := by
    ext i; fin_cases i <;> simp [block0,block1]
  have B : block0 (block1 y) + block1 (block1 y) = block1 y := by
    ext i; fin_cases i <;> simp [block0,block1]
  have C : block0 (block2 y) + block2 (block2 y) = block2 y := by
    ext i; fin_cases i <;> simp [block0,block2]
  have h := rebuild p (block0 y) (block1 y) (block2 y)
  have ha := ab (block0 y)
  have hb := ab (block1 y)
  have hc := ac (block2 y)
  rw [A] at ha
  rw [B] at hb
  rw [C] at hc
  rw [split_y,ab,ac,bc,ha,hb,hc] at h
  exact h.trans (combine a y).symm

end
end Ericksen.AppendixJ.Collision
