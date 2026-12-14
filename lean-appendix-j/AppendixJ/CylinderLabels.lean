import AppendixJ.ComponentLabels

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1800000
open MvPolynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
  {a b : ℂ}

def LabelFrame.cyl (m : Fin 3) (a b : ℂ) :=
  F.orbit (cylinderBrackets m a b) (cylinderRates m a b)

theorem LabelFrame.first_axis (h : F.cyl 0 a b) :
    (F.change true).cyl 2 (-b) (-a) := by
  have p := F.orbit_change true h
  have b' : changeNine true (cylinderBrackets 0 a b) = cylinderBrackets 2 (-b) (-a) := by
    funext i; fin_cases i <;> simp [changeNine,reverseNine,cylinderBrackets]
  have r' : cylinderRates 0 a b ∘ changeAxis true = cylinderRates 2 (-b) (-a) := by
    funext i; fin_cases i <;> simp [changeAxis,reverseAxes,cylinderRates]
  rwa [b',r'] at p

theorem LabelFrame.second_axis (h : F.cyl 1 a b) :
    (F.change false).cyl 0 a b := by
  have p := F.orbit_change false h
  have b' : changeNine false (cylinderBrackets 1 a b) = cylinderBrackets 0 a b := by
    funext i; fin_cases i <;> simp [changeNine,planarNine,cylinderBrackets]
  have r' : cylinderRates 1 a b ∘ changeAxis false = cylinderRates 0 a b := by
    funext i; fin_cases i <;> rfl
  rwa [b',r'] at p

theorem LabelFrame.exchange (h : F.cyl 2 a b) :
    (F.change false).cyl 2 (-b) (-a) := by
  have p := F.orbit_change false h
  have b' : changeNine false (cylinderBrackets 2 a b) = cylinderBrackets 2 (-b) (-a) := by
    funext i; fin_cases i <;> simp [changeNine,planarNine,cylinderBrackets]
  have r' : cylinderRates 2 a b ∘ changeAxis false = cylinderRates 2 (-b) (-a) := by
    funext i; fin_cases i <;> simp [changeAxis,planarAxes,cylinderRates]
  rwa [b',r'] at p

theorem cylinder_rate_slots (a b : ℂ) :
    rateSlots (cylinderBrackets 2 a b) (cylinderRates 2 a b) = cylinderState 2 a b := by
  simp [rateSlots,cylinderState,rateSix,selectSix,cylinderRates,cylinderBrackets,cylinderFirst]
  funext i
  fin_cases i <;> rfl

theorem LabelFrame.chart_hit (h : F.cyl 2 a b) (nb : b ≠ 0) :
    cylinderPoint (a/b) ∈ zeroLocus F.relations := by
  have p := F.orbit_point h b⁻¹
  rw [cylinder_rate_slots] at p
  have e : cylinderPoint (a/b) = fun i => (b⁻¹)^cylinderWeight i * cylinderState 2 a b i := by
    rw [← cylinderState_third_chart]
    funext i
    rw [← cylinderState_scale,inv_mul_cancel₀ nb,div_eq_inv_mul]
  rwa [e]

end
end Ericksen.AppendixJ
