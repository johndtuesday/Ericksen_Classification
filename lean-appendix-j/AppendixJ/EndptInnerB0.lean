import AppendixJ.EndptParameters
import AppendixJ.EndptSeeds

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

/-- First differentiation at zero mixing, before imposing the plane. -/
def innerB0 (_s _u h : ℂ) (y : V) :=
    (-2)*y 2*y 16 +
    (4/(h - 1))*y 3*y 7 +
    (4/(h - 1))*y 3*y 11 +
    (16/(h - 1))*y 4*y 10 +
    (-12/(h - 1))*y 4*y 14 +
    (4/(h - 1))*y 4*y 15 +
    (20)*y 6^2 +
    (-8)*y 6*y 10 +
    (-4/(h - 1))*y 7^2 +
    (-4)*y 8*y 13 +
    (-8)*y 10^2 +
    (4/(h - 1))*y 11^2 +
    (-h)*y 13^2

theorem reduceB0 {s u : ℂ} (spec : Angle.Simple s u) :
    Quadratic.next s u 0 0 3 (qb (gap s u) (Pivot.scale s u)) = innerB0 s u (Pivot.scale s u) := by
  obtain ⟨good,ue⟩ := parameters spec
  funext y
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec]
  simp [rate,speed,Minus.tail20,innerB0]
  generalize Pivot.scale s u = h at good ue ⊢
  simp only [ue,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
