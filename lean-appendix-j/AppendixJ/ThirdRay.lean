import AppendixJ.JetComponents

namespace Ericksen.AppendixJ.Third
noncomputable section
open Polynomial
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000
local notation "R" => Polynomial ℂ

/-- A polynomial cylinder model with a free scale. It will allow us
to change labels even for a point on an arbitrary component. -/
def rayB (m : Fin 3) (a b : ℂ) (j : Fin 9) : R := X * C (cylinderBrackets m a b j)

def scaleD : Derivation ℂ R R := (X^2 : R) • derivative'

def rayD (m : Fin 3) (a b : ℂ) (i : Fin 3) : Derivation ℂ R R :=
  cylinderRates m a b i • scaleD

variable (m : Fin 3) (a b : ℂ)

theorem ray_action (i : Fin 3) (f : R) :
    rayD m a b i f = C (cylinderRates m a b i)*X^2*derivative' f := by
  simp [rayD,scaleD,smul_eq_C_mul,mul_assoc]

theorem ray_first (i j) :
    rayD m a b i (rayB m a b j) = X^2*C (cylinderRates m a b i*cylinderBrackets m a b j) := by
  rw [ray_action,rayB,map_mul C]
  change _ * derivative _ = _
  rw [derivative_mul,derivative_C,derivative_X]
  ring

theorem ray_commute (i j : Fin 3) (f : R) :
    rayD m a b i (rayD m a b j f) - rayD m a b j (rayD m a b i f) = 0 := by
  have act (z : ℂ) : scaleD (z • scaleD f) = z • scaleD (scaleD f) :=
    scaleD.toLinearMap.map_smul z _
  simp only [rayD,Derivation.smul_apply,act]
  rw [smul_comm,sub_self]

theorem ray_bracket (i j : Fin 3) (f : R) :
    rayD m a b i (rayD m a b j f) - rayD m a b j (rayD m a b i f) =
      ∑ k, labelCoeff (rayB m a b) i j k * rayD m a b k f := by
  rw [ray_commute]
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,labelCoeff,rayB,ray_action,cylinderRates,cylinderBrackets] <;> ring

theorem ray_six (k) :
    readSix (rayD m a b) (rayB m a b) k = X^2*C (rateSix (cylinderBrackets m a b) (cylinderRates m a b) k) := by
  fin_cases k <;> exact ray_first _ _ _ _ _

theorem cylinder_slots (m : Fin 3) (a b : ℂ) :
    rateSlots (cylinderBrackets m a b) (cylinderRates m a b) = cylinderState m a b := by
  fin_cases m <;> simp [rateSlots,cylinderState,rateSix,selectSix,cylinderRates,cylinderBrackets,cylinderFirst,show (![0,0] : Fin 2 → ℂ) = fun _ => 0 by funext i; fin_cases i <;> rfl]

end
end Ericksen.AppendixJ.Third
