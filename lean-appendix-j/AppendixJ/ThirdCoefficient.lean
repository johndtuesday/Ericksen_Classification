import AppendixJ.ThirdTaylor
import AppendixJ.ThirdAxial32
import AppendixJ.ThirdAxial35
import AppendixJ.ThirdCommutator53
import AppendixJ.ThirdDerivative80
import AppendixJ.ThirdDerivative113
import AppendixJ.ThirdDerivative192
import AppendixJ.ThirdConditions
import AppendixJ.ThirdCommutator52
import AppendixJ.ThirdDerivative79
import AppendixJ.ThirdMixed32
import AppendixJ.ThirdMixed35
import AppendixJ.ThirdMixed53
import AppendixJ.ThirdMixed80
import AppendixJ.ThirdMixed113
import AppendixJ.ThirdMixed192
import AppendixJ.ThirdMixed0
import AppendixJ.ThirdMixed7
import AppendixJ.ThirdMixed18
import AppendixJ.ThirdMixed52
import AppendixJ.ThirdMixed79

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem read32 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 32 = row32 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (condition s u 25) = _
  rw [curved,get_c32 d,get_qv32 d]
  rfl

theorem read35 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 35 = row35 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (condition s u 28) = _
  rw [curved,get_c35 d,get_qv35 d]
  rfl

theorem read53 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 53 = row53 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (defect (metric s u) 0 1 (tx 1)) = _
  rw [curved,get_c53 d,get_qv53 d]
  rfl

theorem read80 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 80 = row80 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (spatial (metric s u) 1 (condition s u 0)) = _
  rw [curved,get_c80 d,get_qv80 d]
  rfl

theorem read113 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 113 = row113 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (spatial (metric s u) 1 (condition s u 11)) = _
  rw [curved,get_c113 d,get_qv113 d]
  rfl

theorem read192 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 192 = row192 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (spatial (metric s u) 2 (condition s u 37)) = _
  rw [curved,get_c192 d,get_qv192 d]
  rfl

theorem read0 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 0 = row0 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (firstList (metric s u) 0) = _
  rw [curved,get_c0 d,get_qv0 d]
  rfl

theorem read7 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 7 = row7 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (condition s u 0) = _
  rw [curved,get_c7 d,get_qv7 d]
  rfl

theorem read18 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 18 = row18 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (condition s u 11) = _
  rw [curved,get_c18 d,get_qv18 d]
  rfl

theorem read52 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 52 = row52 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (defect (metric s u) 0 1 (tx 0)) = _
  rw [curved,get_c52 d,get_qv52 d]
  rfl

theorem read79 {s u : ℝ} (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    reading s u a (family a x t 0) (two u₅ u₈) 79 = row79 m p a x t u₅ u₈ := by
  change curved a (family a x t 0) (two u₅ u₈) (spatial (metric s u) 0 (condition s u 0)) = _
  rw [curved,get_c79 d,get_qv79 d]
  rfl

end
end Ericksen.AppendixJ.Third
