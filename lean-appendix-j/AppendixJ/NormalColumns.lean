import AppendixJ.NormalInverse
import AppendixJ.NormalTaylor

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

local notation "Q" => Poly 7

def panel (s u a : ℂ) :=
  system (C a : Q) (C (gap s u)) (C (Pivot.scale s u)) (C (ratio s u)) (C u)

theorem panel_eval (s u a : ℂ) (x : Fin 17 → Q) (y : Fin 7 → ℂ) (i : Fin 7) :
    eval y (panel s u a x i) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u (eval y ∘ x) i := by
  change eval y (profile _ _ _ _ _ _ i) = _
  fin_cases i <;> simp [profile,Pivot.first,delta,map_ofNat]

theorem graph_kernel {a p : ℂ} (m h u : ℂ) (an : a ≠ 0) (mn : p*a^2-1 ≠ 0)
    (y : Fin 7 → ℂ) (i : Fin 7) :
    profile a m h p u (linear a m h p (a^2)⁻¹ (2*(p*a^2-1))⁻¹ y) i = 0 := by
  fin_cases i <;> simp [profile,Pivot.first,delta,linear]
  all_goals try field_simp (config := {maxDischargeDepth := 40}) [an,mn]
  all_goals ring <;> simp

variable {s u a : ℂ} {v : Fin 7 → Fin 7 → ℂ}

theorem panel_tangent (c : Chart s u a) : panel s u a (tangent s u a) = 0 := by
  funext i
  apply MvPolynomial.funext
  intro y
  have t : eval y ∘ tangent s u a =
      linear a (gap s u) (Pivot.scale s u) (ratio s u) (a^2)⁻¹
        (2*(ratio s u*a^2-1))⁻¹ y := by
    funext j
    fin_cases j <;> simp [tangent,linear]
  rw [panel_eval,t,graph_kernel _ _ _ c.nz c.minus]
  simp

def column (v : Fin 7 → Fin 7 → ℂ) (j : Fin 7) : Fin 17 → Q :=
  C ∘ insertSolved ℂ (v j)

theorem panel_column (hv : IsInverse s u a v) (j : Fin 7) :
    panel s u a (column v j) = Pi.single j 1 := by
  funext i
  apply MvPolynomial.funext
  intro y
  rw [panel_eval]
  have e : eval y ∘ column v j = insertSolved ℂ (v j) := by ext; simp [column]
  rw [e]
  change jac s u a (v j) i = _
  rw [hv j,Pi.single_apply,Pi.single_apply]
  split <;> simp

/-- Apply the same inverse to all monomials at once. -/
def repair (v : Fin 7 → Fin 7 → ℂ) (r : Fin 7 → Q) : Fin 17 → Q :=
  ∑ j, r j • column v j

theorem panel_repair (hv : IsInverse s u a v) (r : Fin 7 → Q) :
    panel s u a (repair v r) = r := by
  rw [repair,map_sum]
  funext i
  simp [Finset.sum_apply,map_smul,panel_column hv,Pi.single_apply]

theorem repair_free (v : Fin 7 → Fin 7 → ℂ) (r : Fin 7 → Q) (j) :
    repair v r (collisionSlots.free j) = 0 := by
  have h (i) : column v i (collisionSlots.free j) = 0 := by
    have e : insertSolved ℂ (v i) (collisionSlots.free j) = 0 := congrFun (free_zero (v i)) j
    simp [column,e]
  simp [repair,Finset.sum_apply,h]

theorem repair_cut (v : Fin 7 → Fin 7 → ℂ) (r : Fin 7 → Q) {j : Fin 17}
    (hj : j = 0 ∨ j = 1 ∨ j = 4) : repair v r j = 0 := by
  have h (i) : column v i j = 0 := by
    rcases hj with rfl|rfl|rfl <;> exact C.map_zero
  simp [repair,Finset.sum_apply,h]

theorem repair_mem (v : Fin 7 → Fin 7 → ℂ) {J : Ideal Q} {r : Fin 7 → Q}
    (hr : ∀ i, r i ∈ J) (j) : repair v r j ∈ J := by
  simp only [repair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact J.sum_mem fun i _ => J.mul_mem_right _ (hr i)

end
end Ericksen.AppendixJ.Normal
