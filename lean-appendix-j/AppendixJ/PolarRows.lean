import AppendixJ.PolarZeros
import AppendixJ.PolarMotion
import AppendixJ.PolarIndependence
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u : ℝ} {a : ℂ}

theorem last_three (c : Chart s u a) (i : Fin 214)
    (hi : i = 80 ∨ i = 113 ∨ i = 192) :
    corrected s u a (w s u a) i ∈ Section.vars 17 ^ 2 := by
  have f := Normal.forcing c.spec a
  apply subtract_rows c
  · rcases hi with rfl|rfl|rfl
    · change atC a (spatial (metric s u) 1 (condition s u 0)) = 0
      rw [(split_radial a 0 (along f 1) (grade_first _ _)).1,condition_base f 0 (by simp),mul_zero]
    · change atC a (spatial (metric s u) 1 (condition s u 11)) = 0
      rw [(split_radial a 0 (along f 1) grade11).1,condition_base f 11 (by simp),mul_zero]
    · change atC a (spatial (metric s u) 2 (condition s u 37)) = 0
      rw [(split_radial a 0 (along f 2) grade37).1,condition_base f 37 (by simp),mul_zero]
  · intro z h
    rcases hi with rfl|rfl|rfl
    · exact lin80 c.spec f z h
    · exact lin113 c.spec f z h
    · exact lin192 z c

def six (s u : ℝ) (a : ℂ) := corrected s u a (w s u a) ∘ cubicIndices

theorem six_order (c : Chart s u a) (i : Fin 6) :
    six s u a i ∈ Section.vars 17 ^ 2 := by
  fin_cases i
  · exact first_three c 32 (by decide)
  · exact first_three c 35 (by decide)
  · exact first_three c 53 (by decide)
  · exact last_three c 80 (by decide)
  · exact last_three c 113 (by decide)
  · exact last_three c 192 (by decide)

end
end Ericksen.AppendixJ.Polar
