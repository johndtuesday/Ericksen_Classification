import AppendixJ.SweepRatios
import AppendixJ.SweepLinear
import AppendixJ.PencilSupport

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Pivot Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Use precisely the correction family in the nine-row computation. -/
def coefficients (s u a : ℂ) := Quadratic.trim (Pencil.correctedWeights s u a 0)

theorem regular_weights {s u a : ℂ} (c : Chart s u a) (i : Fin 214) (j : Fin 7) :
    Admissible a (fun b => coefficients s u b i j) := by
  have v := Pencil.coordinates c
  by_cases e : i = 156 ∨ i = 28 ∨ i = 41 ∨ i = 76 ∨ i = 109 ∨ i = 110
  · simp only [coefficients,Quadratic.trim,if_pos e]
    exact admissible_const _ _
  simp only [coefficients,Quadratic.trim,if_neg e,Pencil.correctedWeights,Pencil.weights]
  by_cases f : i = 51
  · simp only [if_pos f]
    exact admissible_const _ _
  simp only [if_neg f]
  by_cases g : i = 55
  · simp only [if_pos g]
    fin_cases j
    · exact admissible_const _ 0
    · exact admissible_const _ 0
    · exact admissible_const _ 0
    · exact weight55b c.nz c.p v.jm c.plus
    · exact weight55c c.nz c.p v.jm c.plus
    · exact admissible_const _ 0
    · exact admissible_const _ 0
  simp only [if_neg g]
  by_cases k : i = 178
  · simp only [if_pos k]
    fin_cases j
    · exact admissible_const _ 0
    · exact admissible_const _ 0
    · exact admissible_const _ 0
    · exact weight178b c.plus
    · exact weight178c v.jp c.plus
    · exact admissible_const _ 0
    · exact admissible_const _ 0
  simp only [if_neg k]
  exact admissible_const _ _

variable {s u : ℝ} {a : ℂ} (c : Chart s u a)
include c

theorem corrected_lift (i : Fin 214) :
    Lift (system s u a) (fun t => corrected s u (a+t) (coefficients s u (a+t)) i) :=
  lift_correction (equations s u ∘ selected) (fun b => coefficients s u b i)
    (from_ambient a (equations s u) i)
    (fun j => from_ambient a (equations s u) (selected j)) (regular_weights c i)

/-- The corrected row has order at least two in every nearby fibre.
This is where the full-space comparisons before graph substitution
are essential. -/
theorem uniform (i : Fin 214) (hi : i ∈ indices) :
    corrected s u a (coefficients s u a) i ∈ system s u a ⊔ vars 17 * transverse^2 := by
  have h := (corrected_lift c i).central (d := 2) (by
    filter_upwards [nearby c] with t ht
    obtain ⟨q,hq⟩ := Pencil.nine ht 0
    exact (hq.check i hi).1)
  rwa [add_zero,transverse_eq] at h

end
end Ericksen.AppendixJ.Sweep
