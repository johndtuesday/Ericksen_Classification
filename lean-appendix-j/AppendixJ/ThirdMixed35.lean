import AppendixJ.ThirdForms
import AppendixJ.BalanceBridge
import AppendixJ.TransShift1
import AppendixJ.TransShift2
import AppendixJ.TransShift3
import AppendixJ.TransShift4
import AppendixJ.TransShift5
import AppendixJ.TransShift6

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

theorem get_qv35 (d : Pencil.Data s u m p) (a x t u₅ u₈ : ℂ) :
    polar (fun z => quad a z (condition s u 28)) (family a x t 0) (two u₅ u₈) = qv35 m p a x t u₅ u₈ := by
  have start := Balance.at35 d.spec a
  simp only [polar, start.value, Quadratic.next, d.em, d.eh, Balance.scaledB, qa, qb, Pi.add_apply]
  try simp only [read_w2_2 d a, read_w2_4 d a, read_w2_6 d a, read_w2_7 d a, read_w2_8 d a, read_w2_10 d a,
    read_w2_11 d a, read_w2_13 d a, read_w2_14 d a, w2_2, w2_4, w2_6, w2_7, w2_8, w2_10, w2_11,
    w2_13, w2_14]
  simp [Pi.add_apply,family,two,rate]
  unfold qv35
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (4*p*m*a^2*((m + 1)⁻¹)*x*u₈ + 4*p*a^2*((m + 1)⁻¹)*x*u₈ + 4*m*a^2*((m + 1)⁻¹)*x*u₈ -
    4*m*(p⁻¹)*((m + 1)⁻¹)*x*u₈ - 4*m*((m + 1)⁻¹)*x*u₈ + 4*a^2*((m + 1)⁻¹)*x*u₈ - 4*(p⁻¹)*((m +
    1)⁻¹)*x*u₈ - 4*((m + 1)⁻¹)*x*u₈) * unit0 +
    (4*p*a^2*x*u₈ + 4*a^2*x*u₈ - 4*(p⁻¹)*x*u₈ - 4*x*u₈) * unit2

end
end Ericksen.AppendixJ.Third
