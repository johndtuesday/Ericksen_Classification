import AppendixJ.BalanceRemainders

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

open Polar
local notation "W" => Fin 6 → ℂ

variable {m p a : ℂ} (h : Domain m p a)
include h

theorem primary_reduction (i : Fin 6) :
    let g := primary m p a i
    g.second (B m p a) = 2*m/(m+1)*column0 m p a i ∧
    g.xtt - C m p a*g.xxx = 0 := by
  simp only [Binary.second,primary,B,C]
  generalize multipliers m p a i = v
  generalize column0 m p a i = q
  constructor <;> field_simp (config := {maxDischargeDepth := 40}) [h.jm,h.jp,h.ha,h.lead,h.plus] <;> ring

/-- Row 192 is the only row that contributes after removal of the
conic terms and the first column of the quadratic calculation. -/
theorem reduced (i : Fin 6) :
    let g := binary m p a i
    g.second (B m p a) = 2*m/(m+1)*column0 m p a i +
      (if i = 5 then offset m p a else 0) ∧
    g.xtt - C m p a*g.xxx = (if i = 5 then rise m p a else 0) ∧ g.ttt = 0 := by
  by_cases hi : i = 5
  · subst i
    simp only [binary,if_true]
    exact ⟨last_offset h,last_rise h,trivial⟩
  · simp only [binary,if_neg hi,add_zero]
    exact ⟨(primary_reduction h i).1,(primary_reduction h i).2,rfl⟩

omit h in
theorem dot_last (b : W) (x : ℂ) :
    pairing b (fun i => if i = 5 then x else 0) = b 5*x := by
  simp [pairing_eq]

omit h in
theorem dot_first (b : W) (l x : ℂ) (zero : pairing b (column0 m p a) = 0) :
    pairing b (fun i => l*column0 m p a i + (if i = 5 then x else 0)) = b 5*x := by
  change pairing b (l • column0 m p a + (fun i => if i = 5 then x else 0)) = _
  rw [map_add,map_smul,zero,smul_zero,zero_add,dot_last]

/-- No restriction on the other four quadratic columns enters here. -/
theorem combine (b : W) (zero : pairing b (column0 m p a) = 0)
    (R : Readings) (he : ∀ i, R.binary i = binary m p a i) :
    let g := R.total b
    g.amplitude (B m p a) (C m p a) = b 5*(rise m p a - B m p a*offset m p a) ∧
    g.last (B m p a) (C m p a) = b 5*(- C m p a*offset m p a) := by
  obtain ⟨e,f⟩ := distribute (pairing b) R (B m p a) (C m p a)
  change _ = (R.total b).amplitude _ _ at e
  change _ = (R.total b).last _ _ at f
  dsimp only
  rw [← e,← f]
  have t (l : ℂ) :
      pairing b (fun i => l*(binary m p a i).second (B m p a)) =
        l*(b 5*offset m p a) := by
    change pairing b (l • (fun i => (binary m p a i).second (B m p a))) = _
    simp only [map_smul,smul_eq_mul,(reduced h _).1,dot_first _ _ _ zero]
  have sub (y z : W) : pairing b (fun i => y i - z i) = pairing b y - pairing b z :=
    map_sub (pairing b) y z
  have measure (x : ℂ) (y : W) :
      pairing b (fun i => y i - x*(binary m p a i).second (B m p a)) =
        pairing b y - x*(b 5*offset m p a) := by
    rw [sub,t]
  unfold Readings.signal
  simp only [Readings.signal,he,Binary.amplitude,Binary.last]
  constructor
  · rw [measure (B m p a) (fun i => (binary m p a i).xtt-C m p a*(binary m p a i).xxx)]
    simp only [(reduced h _).2.1,dot_last]
    ring
  · rw [measure (C m p a) (fun i => (binary m p a i).ttt)]
    simp only [(reduced h _).2.2,show (fun _ : Fin 6 => (0:ℂ)) = (0:W) from rfl,map_zero]
    ring

end
end Ericksen.AppendixJ.Balance
