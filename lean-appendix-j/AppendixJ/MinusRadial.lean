import AppendixJ.MinusSeed
import AppendixJ.MinusMixed
import AppendixJ.MinusLower
import AppendixJ.MinusFlat0
import AppendixJ.MinusFlat1
import AppendixJ.MinusFlat2
import AppendixJ.MinusFlat3

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}


/-- The radial derivative does not create a linear term in a row whose
constant and linear terms both vanish. -/
theorem flat_next (f : Force s u a) {g : P} (grade : dilation g = (4:ℂ) • g)
    (h : Flat a g) (k : Fin 3) : Flat a (spatial (metric s u) k g) := by
  constructor
  · rw [(split_radial a 0 (along f k) grade).1,h.1,mul_zero]
  · intro z
    rw [(split_radial a z (along f k) grade).2,h.2,h.2,mul_zero,add_zero]

theorem grade8 (s u : ℂ) :
    dilation (condition s u 8) = (4:ℂ) • condition s u 8 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade19 (s u : ℂ) :
    dilation (condition s u 19) = (4:ℂ) • condition s u 19 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade25 (s u : ℂ) :
    dilation (condition s u 25) = (4:ℂ) • condition s u 25 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade30 (s u : ℂ) :
    dilation (condition s u 30) = (4:ℂ) • condition s u 30 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade34 (s u : ℂ) :
    dilation (condition s u 34) = (4:ℂ) • condition s u 34 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade36 (s u : ℂ) :
    dilation (condition s u 36) = (4:ℂ) • condition s u 36 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade40 (s u : ℂ) :
    dilation (condition s u 40) = (4:ℂ) • condition s u 40 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade33 (s u : ℂ) :
    dilation (condition s u 33) = (4:ℂ) • condition s u 33 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade37 (s u : ℂ) :
    dilation (condition s u 37) = (4:ℂ) • condition s u 37 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]

theorem grade44 (s u : ℂ) :
    dilation (condition s u 44) = (4:ℂ) • condition s u 44 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,
    smul_add,smul_comm (4:ℂ)]


end
end Ericksen.AppendixJ.Minus
