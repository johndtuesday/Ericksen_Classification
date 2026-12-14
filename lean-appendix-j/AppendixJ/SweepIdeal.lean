import AppendixJ.SweepLayout
import AppendixJ.SweepRow
import AppendixJ.SweepGain
import AppendixJ.RelativePolynomial

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

theorem transverse_eq : normalIdeal = transverse := by
  rw [normalIdeal,Section.vars,Ideal.map_span,← Set.range_comp,transverse]
  refine congrArg (fun v : Fin 17 → P => Ideal.span (Set.range v)) ?_
  funext i
  simp [normal,freeze_X]

theorem transverse_le : transverse ≤ vars 17 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [normal]
  split
  · exact Ideal.zero_mem _
  · exact variable_mem _

theorem normal_mem (i : Fin 17) : normal i ∈ transverse :=
  Ideal.subset_span (Set.mem_range_self i)

theorem cut_mem (i : Fin 17) : cut i ∈ transverse := by
  rw [cut]
  split
  · exact Ideal.zero_mem _
  rename_i h
  simpa [normal,show i ≠ 0 from fun e => h (.inl e)] using normal_mem i

theorem unit_germ {K : Ideal P} {f : P} (h : f ∈ K) : germ K f :=
  ⟨1,by simp,by simpa⟩

/- Allow any number of ambient polynomial equations. The restrictions
are imposed after substitution of the moving centre. -/
variable {n : ℕ} (a : ℂ) (F : Fin n → P)

def lineIdeal := movingIdeal a F (layout a)

theorem contains (i : Fin 17) (hi : i = 1 ∨ i = 2 ∨ i = 4) : X i ∈ lineIdeal a F := by
  have e : Ideal.span ({normal 1,measurement (layout a).slots.first normal,
      measurement (layout a).slots.second normal} : Set P) ≤ lineIdeal a F := le_sup_right
  apply e
  apply Ideal.subset_span
  rcases hi with rfl|rfl|rfl <;> simp [measurement,layout,ordinarySection,normal]

theorem roll_sub (i : Fin 17) : roll a i - chart a i ∈ lineIdeal a F := by
  have p := contains a F 1 (.inl rfl)
  have q := contains a F 4 (.inr (.inr rfl))
  by_cases h : i = 0
  · subst i; simp [roll,chart,cut,add_comm]
  by_cases l : i = 1
  · subst i; simp [roll,chart,cut,Ideal.neg_mem_iff,p]
  by_cases m : i = 4
  · subst i; simp [roll,chart,cut,Ideal.neg_mem_iff,q]
  simp [roll,chart,cut,h,l,m]

theorem from_ambient (i : Fin n) : bind₁ (roll a) (F i) ∈ lineIdeal a F := by
  have orig : bind₁ (chart a) (F i) ∈ lineIdeal a F :=
    (show Ideal.span (Set.range (bind₁ (chart a) ∘ F)) ≤ lineIdeal a F from
      le_sup_left) (Ideal.subset_span (Set.mem_range_self i))
  have near := polynomial_readings_congr _ _ _ (roll_sub a F) (F i)
  rw [aeval_eq_bind₁,aeval_eq_bind₁] at near
  simpa using (lineIdeal a F).add_mem near orig

def freeSix : Fin 6 → P := normal ∘ ordinaryFreeSlots
def freeSeven : Fin 7 → P := bind₁ freeSix ∘ restrictToSix

theorem free_mem (i : Fin 7) : freeSeven i ∈ Ideal.span (Set.range freeSix) := by
  have h (j : Fin 6) : freeSix j ∈ Ideal.span (Set.range freeSix) :=
    Ideal.subset_span (Set.mem_range_self _)
  fin_cases i <;> simp [freeSeven,restrictToSix,h]

theorem free_normal (i : Fin 7) : freeSeven i ∈ transverse :=
  (show Ideal.span (Set.range freeSix) ≤ transverse from
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact normal_mem _)) (free_mem i)

theorem same_free (i : Fin 7) :
    cut (collisionSlots.free i) - freeSeven i ∈ lineIdeal a F := by
  fin_cases i <;>
    simp [collisionSlots,cut,freeSeven,freeSix,restrictToSix,ordinaryFreeSlots,normal]
  exact contains a F 2 (.inr (.inl rfl))

theorem solved (i : Fin 7) : cut (ordinarySolvedSlots i) = normal (ordinarySolvedSlots i) := by
  fin_cases i <;> rfl

end
end Ericksen.AppendixJ.Sweep
