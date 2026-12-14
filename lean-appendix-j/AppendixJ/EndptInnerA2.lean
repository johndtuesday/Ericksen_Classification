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
def innerA2 (s u _h : ℂ) (y : V) :=
    (-4*u/s)*y 2*y 5 +
    (-4)*y 3*y 13 +
    (-2)*y 5*y 16 +
    (-4)*y 11*y 13 +
    (-6)*y 12*y 13

theorem reduceA2 {s u : ℂ} (spec : Angle.Simple s u) :
    Quadratic.next s u 0 2 3 (qa 0 (gap s u) (Pivot.scale s u)) = innerA2 s u (Pivot.scale s u) := by
  obtain ⟨good,ue⟩ := parameters spec
  funext y
  simp only [Quadratic.next,polar,qa,qb,speed_eq spec,gap_height spec]
  simp [rate,speed,Minus.tail20,innerA2]
  generalize Pivot.scale s u = h at good ue ⊢
  simp only [ue,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  endpt_ring good y

end
end Ericksen.AppendixJ.Ends
