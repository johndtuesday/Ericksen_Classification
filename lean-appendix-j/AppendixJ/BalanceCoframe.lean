import AppendixJ.BalanceSeed
import AppendixJ.BalanceAxial
import AppendixJ.PolarReadings

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 8400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
open MvPolynomial Jet Section Pivot Normal Quadratic
local notation "F" => Fin 7 → ℂ
variable {s u : ℝ} {a : ℂ}

theorem read_flat {i : Fin 214} {q : (Fin 17 → ℂ) → ℂ}
    (h : Starts a (firstList (metric s u) i) q) (e : Polar.w s u a i = 0) (y : F) :
    Polar.sample 2 (direction s u a y) (corrected s u a (Polar.w s u a) i) =
      q (direction s u a y) := by
  obtain ⟨g,hg,val⟩ := obtain_profile (s:=s) (u:=u) (i:=i) h
  have t : corrected s u a (Polar.w s u a) i = corrected s u a 0 i := by
    simp [corrected,e]
  rw [t,← eval_tangent,← Polar.tangent_sample (tangent_hom s u a),
    Polar.read_congr hg.2.2,Polar.read_homogeneous hg.2.1,val,eval_tangent]

theorem square32 (c : Chart s u a) (y : F) :
    (Polar.readings c).square y 0 = predicted (gap s u) (ratio s u) a y 0 :=
  (read_flat (s:=s) (u:=u) (i:=32) (at32 c.spec a) rfl y).trans (axial_A c y)

theorem square35 (c : Chart s u a) (y : F) :
    (Polar.readings c).square y 1 = predicted (gap s u) (ratio s u) a y 1 :=
  (read_flat (s:=s) (u:=u) (i:=35) (at35 c.spec a) rfl y).trans (axial_B c y)

end
end Ericksen.AppendixJ.Balance
