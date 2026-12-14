import AppendixJ.AxialProjection

/-! Only eight of the 21 rows need a correction. The indices of the
pairs below refer to Plus.seven = [0,7,18,40,52,55,79]. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

abbrev Correction := List (Fin 7 × ℂ)

def weights (a : ℂ) : ℕ → Correction
  | 44 => [(3,(a^2-1)/a^2)]
  | 56 => [(5,(a^2-1)/(2*a)),(3,1-a^2)]
  | 57 => [(5,-a),(3,4*a^2)]
  | 80 => [(0,12*a),(1,-5*a),(2,2)]
  | 113 => [(0,4*a^2),(1,-17*a^2),(6,3*a^2),(2,-7*a),(4,-4*a^2)]
  | 178 => [(5,-1/(2*a)),(3,4)]
  | 298 => [(0,40*a),(1,-a),(6,-5*a),(2,8)]
  | 592 => [(5,-7/(2*a)),(3,18)]
  | _ => []

def correction (s u : ℝ) (a : ℂ) : Correction → Poly 17
  | [] => 0
  | (i,k)::w => C k * Pivot.raw s u a (Plus.seven i) + correction s u a w

def residual (s u : ℝ) (a : ℂ) (i : Fin 700) :=
  bind₁ Sweep.cut (ambientRow s u a i - correction s u a (weights a i.val))

variable {s u : ℝ} {a : ℂ}

theorem correction_mem (w : Correction) : correction s u a w ∈ pivots s u a := by
  induction w with
  | nil => exact Ideal.zero_mem _
  | cons z w ih =>
    rcases z with ⟨i,k⟩
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ih
    exact (show Ideal.span (Set.range (Pivot.raw s u a ∘ Plus.seven)) ≤ pivots s u a
      from le_sup_right) (Ideal.subset_span (Set.mem_range_self i))

theorem cut_diff (p : Poly 17) : p - bind₁ Sweep.cut p ∈ Pivot.cuts := by
  have step (i : Fin 17) : X i - Sweep.cut i ∈ Pivot.cuts := by
    unfold Sweep.cut
    split
    · rename_i h
      rw [sub_zero]
      apply Ideal.subset_span
      rcases h with rfl|rfl|rfl <;> simp
    · simp
  have h := polynomial_readings_congr Pivot.cuts X Sweep.cut step p
  rw [aeval_X_left,AlgHom.id_apply,aeval_eq_bind₁] at h
  exact h

theorem residual_diff (i : Fin 700) :
    ambientRow s u a i - residual s u a i ∈ pivots s u a := by
  have e := (show Pivot.cuts ≤ pivots s u a from le_sup_left)
    (cut_diff (ambientRow s u a i - correction s u a (weights a i.val)))
  rw [residual]
  have t := Ideal.add_mem _ e (correction_mem (s := s) (u := u) (a := a) (weights a i.val))
  rwa [sub_right_comm,sub_add_cancel] at t

theorem residual_mem (i : Fin 700) : residual s u a i ∈ fullSystem s u a := by
  simpa using (fullSystem s u a).sub_mem (ambient_mem i) (pivots_le (residual_diff i))

end
end Ericksen.AppendixJ.Axial
