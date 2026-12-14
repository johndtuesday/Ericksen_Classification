import AppendixJ.QuadReduced

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ} {z w : V}
theorem Quiet.keep (h : Quiet z) (spec : Angle.Simple s u)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) : Quiet (shift s u a i z) := by
  have d := last_lin spec (Normal.forcing spec a) z i hi
  unfold shift
  rw [d]
  rcases hi with rfl|rfl <;> constructor <;>
    simp [turn,rate,bracketLin,gradientLin,terminalLin,h.x5,h.x8,h.x12,h.x13,h.x14,h.x16]

theorem motion0 (spec : Angle.Simple s u) (h : Quiet z) :
    pr (shift s u a 0 z) = on0 a (gap s u) (pr z) := by
  unfold shift
  rw [last_lin spec (Normal.forcing spec a) z 0 (by simp)]
  have sn := sub_ne_zero.mpr spec.u1
  have su := sub_ne_zero.mpr spec.su
  funext i
  fin_cases i <;>
    simp [pr,on0,turn,rate,bracketLin,gradientLin,terminalLin,h.x5,h.x8,h.x12,h.x13,h.x14,h.x16,
      weight_value,gap,div_eq_mul_inv,mul_inv_rev,inv_inv] <;>
    ring

theorem motion1 (spec : Angle.Simple s u) (h : Quiet z) :
    pr (shift s u a 1 z) = on1 a (gap s u) (pr z) := by
  unfold shift
  rw [last_lin spec (Normal.forcing spec a) z 1 (by simp)]
  have sn := sub_ne_zero.mpr spec.u1
  have su := sub_ne_zero.mpr spec.su
  funext i
  fin_cases i <;>
    simp [pr,on1,turn,rate,bracketLin,gradientLin,terminalLin,h.x5,h.x8,h.x12,h.x13,h.x14,h.x16,
      weight_value,gap,div_eq_mul_inv,mul_inv_rev,inv_inv] <;>
    first | ring1 | (field_simp; ring)

local notation "F" => Fin 7 → ℂ
def Reads (q : (V) → ℂ) (f : (F) → ℂ) := ∀ z, Quiet z → q z = f (pr z)

theorem basic_read (m h : ℂ) : Reads (qb m h) (basic m) := by
  intro z e
  simp [qb,basic,pr,e.x8,e.x13,e.x14]

theorem transfer {q : (V) → ℂ} {f : (F) → ℂ} (r : Reads q f) (spec : Angle.Simple s u)
    (n : ℂ) (i : Fin 3) (hi : i = 0 ∨ i = 1) {D : (F) → (F)}
    (d : ∀ {w}, Quiet w → pr (shift s u a i w) = D (pr w)) :
    Reads (next s u a i n q) (act (rate a i) n D f) := by
  intro z h
  have hw := h.keep (a:=a) spec i hi
  rw [next,polar,r z h,r _ (h.add hw),r _ hw,pr_add,d h]
  rfl


end
end Ericksen.AppendixJ.Quadratic
