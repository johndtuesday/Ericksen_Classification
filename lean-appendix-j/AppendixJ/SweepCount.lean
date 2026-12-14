import AppendixJ.SweepAngles

namespace Ericksen.AppendixJ.Sweep
open Pivot
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u a b : ℂ}

/-- Write out the list explicitly. Neither a multiple occurrence nor
a sign convention can remove one of the two roots of each value. -/
theorem explicit (ha : a^2 = -Third.rankValue s u) (hb : b^2 = Third.rankValue s u) :
    possible s u = {none,some 0,some a,some (-a),some b,some (-b)} := by
  classical
  ext k
  cases k with
  | none => simp [possible,exceptionalAngles]
  | some x =>
    rw [member,rankLoss,← ha,← hb]
    simp only [Finset.mem_insert,Finset.mem_singleton,Option.some.injEq,
      Option.some_ne_none,false_or,sq_eq_sq_iff_eq_or_eq_neg,or_assoc]

theorem distinct (spec : Angle.Simple s u) (ha : a^2 = -Third.rankValue s u)
    (hb : b^2 = Third.rankValue s u) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b := by
  have nz := Third.rank_ne spec
  have ne : a^2 ≠ b^2 := by
    rw [ha,hb]
    intro e
    apply nz
    linear_combination -e / 2
  refine ⟨fun e => neg_ne_zero.mpr nz (by rw [← ha,e]; norm_num),
    fun e => nz (by rw [← hb,e]; norm_num),?_,?_⟩
  · intro h; exact ne (by rw [h])
  · intro h; exact ne (by rw [h,neg_sq])

/-- The candidate set has six distinct elements for a simple spectrum.
Actual oversized contacts are only asserted to lie in this set. -/
theorem size (spec : Angle.Simple s u) : (possible s u).card = 6 := by
  classical
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-Third.rankValue s u) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (Third.rankValue s u) (by decide : 0 < 2)
  obtain ⟨x,y,h,k⟩ := distinct spec ha hb
  have j : -a ≠ b := by simpa [neg_eq_iff_eq_neg] using k
  have xa : a ≠ -a := fun h => x (by linear_combination h / 2)
  have xb : b ≠ -b := fun h => y (by linear_combination h / 2)
  rw [explicit ha hb]
  simp [Finset.card_insert_of_not_mem,xa,xb,Ne.symm x,Ne.symm y,x,y,h,k,j,
    Ne.symm (neg_ne_zero.mpr x),Ne.symm (neg_ne_zero.mpr y)]

end
end Ericksen.AppendixJ.Sweep
