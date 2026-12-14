import AppendixJ.RadixIdentity
import AppendixJ.RadixMatch
import AppendixJ.SweepMinor

namespace Ericksen.AppendixJ.Radix
open Jet Balance
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

attribute [local irreducible] matrixOff matrixOn model matrixAt rows heisenbergMinor

/-- The ordinary cleared determinant, before restricting the stretches.
The identity is polynomial and hence also applies on the progression. -/
theorem off : Sweep.OffFormula := by
  intro x y
  have e : model x y = matrixOff x y := by
    ext i j
    unfold model
    exact real_entry x y i j
  exact (congrArg (fun M : Matrix (Fin 14) (Fin 14) ℝ => M.det*(y-1)^12) e.symm).trans
    ((all_reals x y).trans (formula x y))

theorem determinants : Determinants := Sweep.determinants off

variable {s u : ℝ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
include hs lo hi

theorem ordinary_test : Sweep.OffAt s u := Sweep.off_of_formula hs lo hi off

theorem minors (data : Comparisons s u) : Jet.identities s u :=
  Balance.identities hs lo hi determinants data

/-- The sign change is completely accounted for by the ratio of the
outer product to the square of the middle stretch. -/
theorem sign_factor :
    ∃ k : ℝ, 0 < k ∧ (matrixOff ((s-1)/(u-1)) u).det = k * (s*u-1) := by
  let h := (s-1)/(u-1)
  obtain ⟨hn,_,_,hu,eq,_,hx⟩ := heisenberg_chamber hs lo hi
  have e := off h u
  dsimp only at e
  rw [show 1+h*(u-1) = s from eq] at e
  have hu' := sub_pos.mpr hi
  have up := zero_lt_one.trans hi
  have hp : 0 < Balance.poly s u := by
    rw [chamber_eq s u hs.ne']
    exact mul_pos (by positivity) (chamber_pos hx hu')
  have neg : 0 < -h := neg_pos.mpr hn
  have good : 0 < 1-h := by dsimp [h]; linarith
  have lin : s*u-1 = (h*u+1)*(u-1) := by
    calc
      _ = (1+h*(u-1))*u-1 := by rw [show 1+h*(u-1) = s from eq]
      _ = _ := by ring
  refine ⟨8053063680*(-h)^12*u^6*(1-h)^17*s^6*Balance.poly s u/(u-1)^13,by positivity,?_⟩
  rw [lin,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hu)]
  rw [show (u-1)^13 = (u-1)^12*(u-1) from pow_succ _ _,← mul_assoc,e]
  rw [show 1-h = -(h-1) by ring]
  generalize h - 1 = r
  generalize u - 1 = t
  ring

theorem zero_locus : (matrixOff ((s-1)/(u-1)) u).det = 0 ↔ s*u = 1 := by
  obtain ⟨k,h,e⟩ := sign_factor hs lo hi
  rw [e,mul_eq_zero,or_iff_right h.ne',sub_eq_zero]

theorem sign_change :
    ((matrixOff ((s-1)/(u-1)) u).det < 0 ↔ s*u < 1) ∧
    (0 < (matrixOff ((s-1)/(u-1)) u).det ↔ 1 < s*u) := by
  obtain ⟨k,h,e⟩ := sign_factor hs lo hi
  rw [e,mul_pos_iff_of_pos_left h,sub_pos]
  refine ⟨⟨?_,fun l => mul_neg_of_pos_of_neg h (sub_neg.mpr l)⟩,Iff.rfl⟩
  exact fun n => lt_of_not_ge fun l => (not_le_of_gt n) (mul_nonneg h.le (sub_nonneg.mpr l))

end
end Ericksen.AppendixJ.Radix
