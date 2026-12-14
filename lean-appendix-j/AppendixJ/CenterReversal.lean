import AppendixJ.ComponentLabels

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 620000
open MvPolynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
  {v w s u : ℂ}

def centerHead (v w : ℂ) : Fin 9 → ℂ := ![w,w*v,w*w,-v,-v*v,-v*w,1,v,w]

theorem centerHead_eq (v w : ℂ) : bracketHead (heisenbergState v w) = centerHead v w := by
  funext j
  fin_cases j <;> rfl

def LabelFrame.center (v w : ℂ) : Prop :=
  ∃ c : ℂˣ, F.orbit (fun j => (c : ℂ) * centerHead v w j) 0

theorem LabelFrame.center_point (h : F.center v w) :
    heisenbergState v w ∈ zeroLocus F.relations := by
  obtain ⟨c,hc⟩ := h
  have eq : (fun k => (c : ℂ)⁻¹ ^ cylinderWeight k *
      rateSlots (fun j => (c : ℂ) * centerHead v w j) 0 k) = heisenbergState v w := by
    funext k
    have one (i : Fin 9) : (c : ℂ)⁻¹ ^ (1:ℕ) * ((c : ℂ) * centerHead v w i) = centerHead v w i := by
      rw [pow_one,inv_mul_cancel_left₀ c.ne_zero]
    have rest (n : ℕ) : (c : ℂ)⁻¹ ^ n * 0 = 0 := mul_zero _
    have zero : rateSix (fun j => (c : ℂ) * centerHead v w j) 0 = 0 := by
      funext i
      fin_cases i <;> simp [rateSix,selectSix]
    unfold rateSlots
    rw [zero]
    simp only [Pi.zero_apply,mul_zero]
    fin_cases k
    · exact one 0
    · exact one 1
    · exact one 2
    · exact one 3
    · exact one 4
    · exact one 5
    · exact one 6
    · exact one 7
    · exact one 8
    all_goals exact rest _
  rw [← eq]
  exact F.orbit_point hc _

theorem reversed_null (hs : s ≠ 1) (h : jointNullCenter s u ![1,v,w]) :
    w ≠ 0 ∧ jointNullCenter u s ![1,v/w,1/w] := by
  change 1^2 + v^2 + w^2 = 0 ∧ s * 1^2 + v^2 + u * w^2 = 0 at h
  have nz : w ≠ 0 := by
    intro he
    apply hs
    rw [he] at h
    linear_combination h.2 - h.1
  refine ⟨nz,?_⟩
  change 1^2 + (v/w)^2 + (1/w)^2 = 0 ∧ u * 1^2 + (v/w)^2 + s * (1/w)^2 = 0
  constructor
  · field_simp
    linear_combination h.1
  · field_simp
    linear_combination h.2

theorem reverse_center_head (c : ℂ) (nw : w ≠ 0) :
    changeNine true (fun j => c * centerHead v w j) =
      fun j => (-c*w^2) * centerHead (v/w) (1/w) j := by
  funext k
  fin_cases k <;> dsimp [changeNine,reverseNine,centerHead] <;> field_simp <;> ring_nf <;> simp

theorem LabelFrame.reverse_center (nw : w ≠ 0) (h : F.center v w) :
    (F.change true).center (v/w) (1/w) := by
  obtain ⟨c,hc⟩ := h
  let z := Units.mk0 (-(c : ℂ)*w^2) (by have := c.ne_zero; exact mul_ne_zero (neg_ne_zero.mpr this) (pow_ne_zero 2 nw))
  have rev := F.orbit_change true hc
  rw [reverse_center_head _ nw] at rev
  exact ⟨z,rev⟩

end
end Ericksen.AppendixJ
