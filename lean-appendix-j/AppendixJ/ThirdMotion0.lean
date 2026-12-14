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
theorem move0 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    shift s u a 0 (family a x t b) = family a (-x) (-t) b := by
  funext j
  fin_cases j
  · change shift s u a 0 _ 0 = _
    rw [read_w0_0 d]
    simp [w0_0,family]
  · change shift s u a 0 _ 1 = _
    rw [read_w0_1 d]
    simp [w0_1,family]
  · change shift s u a 0 _ 2 = _
    rw [read_w0_2 d]
    simp [w0_2,family]
    all_goals ring
  · change shift s u a 0 _ 3 = _
    rw [read_w0_3 d]
    simp [w0_3,family]
  · change shift s u a 0 _ 4 = _
    rw [read_w0_4 d]
    simp [w0_4,family]
    all_goals ring
  · change shift s u a 0 _ 5 = _
    rw [read_w0_5 d]
    simp [w0_5,family]
  · change shift s u a 0 _ 6 = _
    rw [read_w0_6 d]
    simp [w0_6,family]
  · change shift s u a 0 _ 7 = _
    rw [read_w0_7 d]
    simp [w0_7,family]
  · change shift s u a 0 _ 8 = _
    rw [read_w0_8 d]
    simp [w0_8,family]
  · change shift s u a 0 _ 9 = _
    rw [read_w0_9 d]
    simp [w0_9,family]
  · change shift s u a 0 _ 10 = _
    rw [read_w0_10 d]
    simp [w0_10,family]
  · change shift s u a 0 _ 11 = _
    rw [read_w0_11 d]
    simp [w0_11,family]
  · change shift s u a 0 _ 12 = _
    rw [read_w0_12 d]
    simp [w0_12,family]
  · change shift s u a 0 _ 13 = _
    rw [read_w0_13 d]
    simp [w0_13,family]
  · change shift s u a 0 _ 14 = _
    rw [read_w0_14 d]
    simp [w0_14,family]
  · change shift s u a 0 _ 15 = _
    rw [read_w0_15 d]
    simp [w0_15,family]
  · change shift s u a 0 _ 16 = _
    rw [read_w0_16 d]
    simp [w0_16,family]

end
end Ericksen.AppendixJ.Third
