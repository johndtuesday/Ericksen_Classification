import AppendixJ.ThirdForms
import AppendixJ.TransDerivative113

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem get_qv113 (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    polar (fun z => quad a z (spatial (metric s u) 1 (condition s u 11))) (family a x t 0) (two u₅ u₈) = qv113 m p a x t u₅ u₈ := by
  simp [polar,read_q113 d a,q113,family,two,Pi.add_apply]
  unfold qv113
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
