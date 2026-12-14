import AppendixJ.RayClassification

set_option maxHeartbeats 3000000
namespace Ericksen.AppendixJ

theorem cylinder_slots_0 (a b : ℂ) :
    cylinderState 0 a b = ![0,0,0,0,0,0,0,a,b,0,0,0,0,0,-a*b,0,0] := by
  funext n
  fin_cases n <;> rfl

theorem cylinder_slots_1 (a b : ℂ) :
    cylinderState 1 a b = ![0,0,0,a,0,b,0,0,0,0,0,0,-a*b,0,0,0,0] := by
  funext n
  fin_cases n <;> rfl

theorem cylinder_slots_2 (a b : ℂ) :
    cylinderState 2 a b = ![a,b,0,0,0,0,0,0,0,-a*b,0,0,0,0,0,0,0] := by
  funext n
  fin_cases n <;> rfl

/-- Recover every coordinate, including the last two weighted readings.
The zero bracket forces the vertex, whatever the rate. -/
theorem ray_readings {x : Fin 17 → ℂ} {k : Fin 3 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (nx : x ≠ 0) (sel : SelectedDerivatives x F) (col : ∀ j, F.col j = k j • jetEuler x)
    (shape : RayShape (readConstant x) (k 0) (k 1) (k 2)) :
    ∃ m a b, x = cylinderState m a b ∧ k = cylinderRates m a b := by
  obtain ⟨s9,s10,s11,s12,s13,s14,s15,s16⟩ := stationary_selected_slots sel k col
  rcases shape with br|⟨z,br⟩|⟨z,br⟩|⟨z,br⟩
  all_goals
    simp only [readConstant,ConstantBracket.mk.injEq,neg_eq_iff_eq_neg,neg_zero,neg_neg] at br
    obtain ⟨u6,u4,u2,u1,u5,u8,u0,u3,u7⟩ := br
  · exfalso
    apply nx
    funext n
    fin_cases n <;> simp [u0,u1,u2,u3,u4,u5,u6,u7,u8,s9,s10,s11,s12,s13,s14,s15,s16]
  · refine ⟨0,-k 2,k 1,?_,?_⟩
    · rw [cylinder_slots_0]
      funext n
      fin_cases n <;> simp [u0,u1,u2,u3,u4,u5,u6,u7,u8,s9,s10,s11,s12,s13,s14,s15,s16,z]
    · funext n
      fin_cases n <;> simp [cylinderRates,z]
  · refine ⟨1,-k 2,k 0,?_,?_⟩
    · rw [cylinder_slots_1]
      funext n
      fin_cases n <;> simp [u0,u1,u2,u3,u4,u5,u6,u7,u8,s9,s10,s11,s12,s13,s14,s15,s16,z]
    · funext n
      fin_cases n <;> simp [cylinderRates,z]
  · refine ⟨2,-k 1,k 0,?_,?_⟩
    · rw [cylinder_slots_2]
      funext n
      fin_cases n <;> simp [u0,u1,u2,u3,u4,u5,u6,u7,u8,s9,s10,s11,s12,s13,s14,s15,s16,z]
    · funext n
      fin_cases n <;> simp [cylinderRates,z]

end Ericksen.AppendixJ
