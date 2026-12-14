import AppendixJ.SweepIdeal
import AppendixJ.PlusDomain

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Sweep
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ


/-- Use the same forms and cuts as G₊. We prove their squares in the
order z₁₃, z₆, z₇+z₁₁, z₁₁, z₉, z₂ to exploit the middle block. -/
def sequence : Fin 6 → Fin 6 := ![2,0,3,4,1,5]

theorem reordered : Function.Bijective sequence :=
  ⟨by unfold Function.Injective; decide,by unfold Function.Surjective; decide⟩

def positive : NormalSection 7 6 :=
  ⟨plusSection.slots, plusReadings ∘ sequence, fun _ => 2, by
    intro v hv
    apply plus_readings_separate v
    intro i
    obtain ⟨j,rfl⟩ := reordered.2 i
    exact hv j⟩

variable {n : ℕ} (a : ℂ) (F : Fin n → P)

def sectionIdeal := movingIdeal a F positive

theorem has_cut (i : Fin 17) (hi : i = 1 ∨ i = 15 ∨ i = 4) : X i ∈ sectionIdeal a F := by
  have e : Ideal.span ({normal 1,measurement positive.slots.first normal,
      measurement positive.slots.second normal} : Set P) ≤ sectionIdeal a F := le_sup_right
  apply e
  apply Ideal.subset_span
  rcases hi with rfl|rfl|rfl <;> simp [measurement,positive,plusSection,normal]

theorem roll_difference (i : Fin 17) : roll a i - chart a i ∈ sectionIdeal a F := by
  have p := has_cut a F 1 (.inl rfl)
  have q := has_cut a F 4 (.inr (.inr rfl))
  by_cases h : i = 0
  · subst i; simp [roll,chart,cut,add_comm]
  by_cases l : i = 1
  · subst i; simp [roll,chart,cut,Ideal.neg_mem_iff,p]
  by_cases m : i = 4
  · subst i; simp [roll,chart,cut,Ideal.neg_mem_iff,q]
  simp [roll,chart,cut,h,l,m]

theorem ambient_row (i : Fin n) : bind₁ (roll a) (F i) ∈ sectionIdeal a F := by
  have orig : bind₁ (chart a) (F i) ∈ sectionIdeal a F :=
    (show Ideal.span (Set.range (bind₁ (chart a) ∘ F)) ≤ sectionIdeal a F from
      le_sup_left) (Ideal.subset_span (Set.mem_range_self i))
  have near := polynomial_readings_congr _ _ _ (roll_difference a F) (F i)
  rw [aeval_eq_bind₁,aeval_eq_bind₁] at near
  simpa using (sectionIdeal a F).add_mem near orig

def sixFree : Fin 6 → P := normal ∘ plusSection.slots.free
def sevenFree : Fin 7 → P := bind₁ sixFree ∘ six

theorem six_span (i : Fin 7) : sevenFree i ∈ Ideal.span (Set.range sixFree) := by
  have h (j : Fin 6) : sixFree j ∈ Ideal.span (Set.range sixFree) :=
    Ideal.subset_span (Set.mem_range_self _)
  fin_cases i <;> simp [sevenFree,six,h]

theorem seven_normal (i : Fin 7) : sevenFree i ∈ transverse :=
  (show Ideal.span (Set.range sixFree) ≤ transverse from
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact normal_mem _)) (six_span i)

theorem match_free (i : Fin 7) :
    cut (collisionSlots.free i) - sevenFree i ∈ sectionIdeal a F := by
  fin_cases i <;>
    simp [collisionSlots,cut,sevenFree,sixFree,six,plusSection,normal]
  exact has_cut a F 15 (.inr (.inl rfl))

theorem solved_cut (i : Fin 7) : cut (plusSection.slots.solved i) = normal (plusSection.slots.solved i) := by
  fin_cases i <;> rfl

end
end Ericksen.AppendixJ.Plus
