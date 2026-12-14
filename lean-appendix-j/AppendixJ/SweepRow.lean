import AppendixJ.SweepFractions
import AppendixJ.SectionTranslate

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Keep the longitudinal displacement free, with the remaining normal
coordinates measured from the cylinder at the current angle. -/
def cut (i : Fin 17) : P := if i = 0 ∨ i = 1 ∨ i = 4 then 0 else X i

def roll (a : ℂ) (i : Fin 17) : P :=
  cut i + C (cylinderPoint a i) + (if i = 0 then X 0 else 0) -
    (if i = 9 then X 0 else 0)

def row (a : ℂ) (f : P) : P := bind₁ cut (translated a f)

theorem at_angle (a t : ℂ) (f : P) :
    freeze t (bind₁ (roll a) f) = row (a+t) f := by
  rw [freeze,bind₁_bind₁,row,translated,bind₁_bind₁]
  refine congrArg (fun w : Fin 17 → P => bind₁ w f) ?_
  funext i
  fin_cases i <;> simp [roll,cut,cylinderPoint,cylinderPolynomials]
  ring

theorem again (p : P) : bind₁ cut (bind₁ cut p) = bind₁ cut p := by
  rw [bind₁_bind₁]
  refine congrArg (fun w : Fin 17 → P => bind₁ w p) ?_
  funext i
  simp only [cut]
  split <;> simp_all [cut]

variable {K : Ideal P} {a : ℂ} {f : P}

theorem lift_row (h : bind₁ (roll a) f ∈ K) : Lift K (fun t => row (a+t) f) := by
  simpa only [at_angle] using lift_mem h

theorem lift_correction {n : ℕ} (g : Fin n → P) (w : ℂ → Fin n → ℂ)
    (h : bind₁ (roll a) f ∈ K) (k : ∀ j, bind₁ (roll a) (g j) ∈ K)
    (v : ∀ j, Admissible a (fun b => w b j)) :
    Lift K (fun t => bind₁ cut (translated (a+t) f -
      ∑ j, C (w (a+t) j) * translated (a+t) (g j))) := by
  simp only [map_sub,map_sum,map_mul,bind₁_C_right]
  exact (lift_row h).sub (sum_lift Finset.univ
    (fun j t => C (w (a+t) j) * row (a+t) (g j))
    (fun j => (lift_row (k j)).scale (v j)))

end
end Ericksen.AppendixJ.Sweep
