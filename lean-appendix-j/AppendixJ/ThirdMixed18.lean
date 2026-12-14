import AppendixJ.ThirdForms
import AppendixJ.TransConditions1
import AppendixJ.TransConditions2

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem get_qv18 (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    polar (fun z => quad a z (condition s u 11)) (family a x t 0) (two u₅ u₈) = qv18 m p a x t u₅ u₈ := by
  simp [polar,read_q18 d a,q18,family,two,Pi.add_apply]
  unfold qv18
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

end
end Ericksen.AppendixJ.Third
