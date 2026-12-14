import AppendixJ.PlusCombinations
import AppendixJ.SweepWeights

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ} {i : Fin 214}
def correctedAt (s u : ℝ) (a : ℂ) := corrected s u a (coefficients s u a)

theorem unmodified (hi : i = 156 ∨ i ∈ Set.range five) :
    correctedAt s u a i = F s u a i := by
  have e : i = 156 ∨ i = 28 ∨ i = 41 ∨ i = 76 ∨ i = 109 ∨ i = 110 := by
    rcases hi with h | ⟨j,rfl⟩
    · exact Or.inl h
    fin_cases j <;> simp [five]
  simp [correctedAt,corrected,coefficients,Quadratic.trim,e,F,show cutVar = cut from rfl]

theorem two_weights {b c : ℂ} (h : coefficients s u a i = ![0,0,0,b,c,0,0]) :
    correctedAt s u a i = F s u a i - (C b * F s u a 40 + C c * F s u a 44) := by
  simp [correctedAt,corrected,h,Fin.sum_univ_succ,selected,show cutVar = cut from rfl,F]

theorem side_eq (s u : ℝ) (a : ℂ) : side s u a = correctedAt s u a 51 := by
  rw [two_weights (b := 0) (c := 1/ratio s u) rfl]
  simp [side]

theorem end_eq (c : Chart s u a) :
    endRow s u a = C (weightB (gap s u) (ratio s u) a)*correctedAt s u a 55 := by
  obtain ⟨h,g⟩ := clear55 (Pencil.regular c)
  rw [two_weights (b := Pencil.b55 (gap s u) (ratio s u) a)
    (c := Pencil.c55 (gap s u) (ratio s u) a) rfl]
  unfold endRow
  dsimp only
  rw [← h,← g,map_mul,map_mul]
  ring

theorem ninth_eq (c : Chart s u a) :
    ninthRow s u a = C (ell (gap s u) (ratio s u) a)*correctedAt s u a 178 -
      C (mu (gap s u) (ratio s u) a)*correctedAt s u a 55 := by
  obtain ⟨h,g⟩ := clear178 (Pencil.regular c)
  rw [two_weights (b := Pencil.b178 (ratio s u) a) (c := Pencil.c178 (ratio s u) a) rfl,
    two_weights (b := Pencil.b55 (gap s u) (ratio s u) a)
      (c := Pencil.c55 (gap s u) (ratio s u) a) rfl]
  unfold ninthRow
  dsimp only
  rw [← h,← g]
  simp only [map_sub,map_mul]
  ring

theorem order_two (c : Chart s u a) (hi : i ∈ indices) :
    correctedAt s u a i ∈ vars 17^2 := by
  obtain ⟨_,d⟩ := Pencil.nine c 0
  exact (d.check i hi).1

theorem end_high (c : Chart s u a) : endRow s u a ∈ vars 17^2 := by
  rw [end_eq c]
  exact Ideal.mul_mem_left _ _ (order_two c (Or.inl (by simp)))

theorem additional_center (c : Chart s u a) : F s u a 55 ∈ vars 17 := by
  have t : correctedAt s u a 55 ∈ vars 17^2 := order_two c (Or.inl (by simp))
  rw [two_weights (b := Pencil.b55 (gap s u) (ratio s u) a)
    (c := Pencil.c55 (gap s u) (ratio s u) a) rfl,pow_two] at t
  have f : F s u a 40 ∈ vars 17 := pivot_center c 3
  have g : F s u a 44 ∈ vars 17 := pivot_center c 4
  simpa only [sub_add_cancel] using (Section.vars 17).add_mem (Ideal.mul_le_left t)
    ((Section.vars 17).add_mem ((Section.vars 17).mul_mem_left (C (Pencil.b55 (gap s u) (ratio s u) a)) f)
      ((Section.vars 17).mul_mem_left (C (Pencil.c55 (gap s u) (ratio s u) a)) g))

end
end Ericksen.AppendixJ.Plus
