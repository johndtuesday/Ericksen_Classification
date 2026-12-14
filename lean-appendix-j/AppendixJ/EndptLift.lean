import AppendixJ.EndptAdjust
import AppendixJ.MinusTaylor

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

open Sweep
def ambient (c : Cut) (s u : ℂ) := movingIdeal 0 (Minus.source s u) (layout c)
def corrected (s u a : ℂ) (i : Fin 214) :=
  adjust a (gap s u) (ratio s u) (Minus.source s u) i

variable (c : Cut) (s u : ℂ) (i : Fin 214)

theorem row_mem : bind₁ (chart 0) (Minus.source s u i) ∈ ambient c s u := by
  apply (show Ideal.span (Set.range (bind₁ (chart 0) ∘ Minus.source s u)) ≤ ambient c s u
    from le_sup_left)
  exact Ideal.subset_span ⟨i,rfl⟩

theorem raw_lift : Lift (ambient c s u) (fun t => Minus.fibre (0+t) (Minus.source s u i)) := by
  simpa only [Minus.at_angle] using lift_mem (row_mem c s u i)

/-- Choose the coefficients at the moving angle in the ambient ring. -/
theorem corrected_lift :
    Lift (ambient c s u) (fun t => Minus.fibre (0+t) (corrected s u (0+t) i)) := by
  let R := bind₁ (chart 0) ∘ Minus.source s u
  let g := adjust (X 0 : P) (C (gap s u)) (C (ratio s u)) R i
  have all (j) : R j ∈ ambient c s u := row_mem c s u j
  have h : g ∈ ambient c s u := by
    simp only [g,adjust,smul_eq_mul]
    split <;> repeat' first | apply Ideal.sub_mem | apply Ideal.add_mem | apply Ideal.mul_mem_left | apply all
  have e (t : ℂ) : Sweep.freeze t g = Minus.fibre (0+t) (corrected s u (0+t) i) := by
    have lift (j : Fin 214) : Sweep.freeze t (R j) = Minus.fibre (0+t) (Minus.source s u j) :=
      Minus.at_angle _ _ _
    have x (w : ℂ) : Sweep.freeze t (C w) = C w := bind₁_C_right _ _
    simp only [g,corrected,adjust,smul_eq_mul]
    split <;> simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,lift,x,
      freeze_X] <;> simp [Minus.fibre,translated,smul_eq_C_mul,map_ofNat]
  simpa only [e] using lift_mem h

end
end Ericksen.AppendixJ.Ends
