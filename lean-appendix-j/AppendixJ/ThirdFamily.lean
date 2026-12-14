import AppendixJ.PolarLayer

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
variable {m p a : ℂ}

/-- The binary plane, enlarged by the direction produced by the
third spatial derivative. Its second parameter is T/(2a). -/
def family (a x t b : ℂ) : Fin 17 → ℂ :=
  ![-a*b,-b,x,t,0,0,0,t,0,2*a*b,-a*t,-t,0,0,0,2*a*t,0]

/-- An arbitrary correction in the two normal coordinates. -/
def two (u₅ u₈ : ℂ) : Fin 17 → ℂ :=
  ![0,0,0,0,0,u₅,0,0,u₈,0,0,0,0,0,0,0,0]

theorem plus (a x t b X T B : ℂ) :
    family a x t b + family a X T B = family a (x+X) (t+T) (b+B) := by
  funext i
  fin_cases i <;> simp [family] <;> ring

theorem minus (a x t b X T B : ℂ) :
    family a x t b - family a X T B = family a (x-X) (t-T) (b-B) := by
  funext i
  fin_cases i <;> simp [family] <;> ring

end
end Ericksen.AppendixJ.Third
