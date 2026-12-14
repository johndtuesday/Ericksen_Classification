import AppendixJ.PencilHigher
import AppendixJ.PencilFlat
import AppendixJ.PencilParameters
import AppendixJ.PencilRead1
import AppendixJ.PencilRead2
import AppendixJ.PencilSlice51
import AppendixJ.PencilSlice55
import AppendixJ.PencilSlice178

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

variable {s u : ℝ} (w : Fin 214 → Fin 7 → ℂ) (c : Chart s u a)
include c

theorem obtain51 :
    ∃ q, agrees (tangent s u a) (corrected s u a (weights (gap s u) (ratio s u) a w) 51) 2 q ∧
      q - C (nextFactor s u a)*L a^2 ∈ stageTwo := by
  have d := coordinates c
  have r0 := regular c
  obtain ⟨q,h,e⟩ := profile_of (s:=s) (u:=u) (i:=51)
    (w:=weights (gap s u) (ratio s u) a w) (b:=0) (c:=(1/ratio s u)) (by rfl)
    (centered_row c.spec a _ _ (by decide)) (flat51 d r0)
  refine ⟨q,h,?_⟩

  apply restrict_square (ww (gap s u) (ratio s u) a) (wl (gap s u) (ratio s u) a)
    (Pencil.wt (gap s u) (ratio s u) a)
  intro y f z
  have e0 : Quiet (direction s u a y) := on_cut f
  rw [map_sub,e]
  simp only [subtract,as51,map_sub,map_smul,map_add,zero_smul,zero_add,smul_eq_mul,
    read_n51 d a _ e0,read_n44 d a _ e0]
  simp only [on_slice y f z,slice51 r0]
  simp [L,next_scalar d r0]
  ring

theorem obtain55 :
    ∃ q, agrees (tangent s u a) (corrected s u a (weights (gap s u) (ratio s u) a w) 55) 2 q ∧
      q - row55 s u a ∈ stageThree a := by
  have d := coordinates c
  have r0 := regular c
  obtain ⟨q,h,e⟩ := profile_of (s:=s) (u:=u) (i:=55)
    (w:=weights (gap s u) (ratio s u) a w) (b:=(b55 (gap s u) (ratio s u) a)) (c:=(c55 (gap s u) (ratio s u) a)) (by rfl)
    (centered_row c.spec a _ _ (by decide)) (flat55 d r0)
  refine ⟨q,h,?_⟩
  apply restrict_three
  intro y f z l t
  have e0 : Quiet (direction s u a y) := on_cut f
  rw [map_sub,e]
  simp only [subtract,as55,map_sub,map_smul,map_add,smul_eq_mul,
    read_n55 d a _ e0,read_n40 d a _ e0,read_n44 d a _ e0]
  simp only [on_plane y f z l t,plane55 r0]
  simp [row55,pencil_scalar d r0,lead_scalar d r0,r]

theorem obtain178 :
    ∃ q, agrees (tangent s u a) (corrected s u a (weights (gap s u) (ratio s u) a w) 178) 2 q ∧
      q - row178 s u a ∈ stageThree a := by
  have d := coordinates c
  have r0 := regular c
  obtain ⟨q,h,e⟩ := profile_of (s:=s) (u:=u) (i:=178)
    (w:=weights (gap s u) (ratio s u) a w) (b:=(b178 (ratio s u) a)) (c:=(c178 (ratio s u) a)) (by rfl)
    (centered_row c.spec a _ _ (by decide)) (flat178 d r0)
  refine ⟨q,h,?_⟩
  apply restrict_three
  intro y f z l t
  have e0 : Quiet (direction s u a y) := on_cut f
  rw [map_sub,e]
  simp only [subtract,as178,map_sub,map_smul,map_add,smul_eq_mul,
    read_n178 d a _ e0,read_n40 d a _ e0,read_n44 d a _ e0]
  simp only [on_plane y f z l t,plane178 r0]
  simp [row178,pencil_scalar d r0,lead_scalar d r0,r]
  ring

end
end Ericksen.AppendixJ.Pencil
