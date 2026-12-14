import AppendixJ.TransShift1
import AppendixJ.TransShift2
import AppendixJ.TransShift3
import AppendixJ.TransShift4
import AppendixJ.TransShift5
import AppendixJ.TransShift6
import AppendixJ.ThirdFamily

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

/-- Action of the linearized spatial field after removal of the radial part. -/
theorem move1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    shift s u a 1 (family a x t b) = family a (a*x) (a*t) (-a*b) := by
  funext j
  fin_cases j
  · change shift s u a 1 _ 0 = _
    rw [read_w1_0 d]
    simp [w1_0,family]
  · change shift s u a 1 _ 1 = _
    rw [read_w1_1 d]
    simp [w1_1,family]
    all_goals ring
  · change shift s u a 1 _ 2 = _
    rw [read_w1_2 d]
    simp [w1_2,family]
  · change shift s u a 1 _ 3 = _
    rw [read_w1_3 d]
    simp [w1_3,family]
  · change shift s u a 1 _ 4 = _
    rw [read_w1_4 d]
    simp [w1_4,family]
  · change shift s u a 1 _ 5 = _
    rw [read_w1_5 d]
    simp [w1_5,family]
  · change shift s u a 1 _ 6 = _
    rw [read_w1_6 d]
    simp [w1_6,family]
  · change shift s u a 1 _ 7 = _
    rw [read_w1_7 d]
    simp [w1_7,family]
  · change shift s u a 1 _ 8 = _
    rw [read_w1_8 d]
    simp [w1_8,family]
  · change shift s u a 1 _ 9 = _
    rw [read_w1_9 d]
    simp [w1_9,family]
    all_goals ring
  · change shift s u a 1 _ 10 = _
    rw [read_w1_10 d]
    simp [w1_10,family]
    all_goals ring
  · change shift s u a 1 _ 11 = _
    rw [read_w1_11 d]
    simp [w1_11,family]
  · change shift s u a 1 _ 12 = _
    rw [read_w1_12 d]
    simp [w1_12,family]
  · change shift s u a 1 _ 13 = _
    rw [read_w1_13 d]
    simp [w1_13,family]
  · change shift s u a 1 _ 14 = _
    rw [read_w1_14 d]
    simp [w1_14,family]
  · change shift s u a 1 _ 15 = _
    rw [read_w1_15 d]
    simp [w1_15,family]
    all_goals ring
  · change shift s u a 1 _ 16 = _
    rw [read_w1_16 d]
    simp [w1_16,family]

end
end Ericksen.AppendixJ.Third
