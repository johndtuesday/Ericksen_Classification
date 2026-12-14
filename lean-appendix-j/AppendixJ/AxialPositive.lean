import AppendixJ.AxialAxes4
import AppendixJ.AxialMixed4

/-! The same second quartic suffices on both axes. After factoring a^11
and the factor 4a³(a²-1), the remaining factor has positive coefficients in -a². This uses only the
collision equation, including the specializations of Table 26. -/
namespace Ericksen.AppendixJ.Axial
open Radix
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

def positivePart {B : Type} [CommRing B] (b : B) : B :=
  12441600*(b^10+1) + 791285760*(b^9+b) + 10433525760*(b^8+b^2) +
    46601256960*(b^7+b^3) + 68543262720*(b^6+b^4) + 63193374720*b^5

theorem positive {b : ℝ} (hb : 0 < b) : 0 < positivePart b := by
  unfold positivePart
  positivity

theorem factor (a : ℂ) :
    axesFactor.read a 0 = 4*a^14*(a^2-1)*positivePart (-(a^2)) := by
  norm_num [axesFactor,Form.read,positivePart]
  ring

variable {u : ℝ} {a : ℂ}

theorem parameter (ua : (u:ℂ)*a^2 = -1) : a ≠ 0 := by
  intro e
  simp [e] at ua

theorem gap (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) : a^2-1 ≠ 0 := by
  intro h
  have e : (u:ℂ) = -1 := by simpa [sub_eq_zero.mp h] using ua
  have f : u = -1 := by exact_mod_cast e
  linarith

theorem mixed_factor (a : ℂ) : mixedFactor.read a 0 = 768*a^6*(a^2-1) := by
  norm_num [mixedFactor,Form.read]
  ring

theorem mixed_nonzero (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) : mixedFactor.read a 0 ≠ 0 := by
  rw [mixed_factor]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (parameter ua))) (gap hu ua)

theorem axes_nonzero (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) : axesFactor.read a 0 ≠ 0 := by
  have nz : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have eq : -(a^2) = ((u⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ nz
    rw [mul_neg,ua,neg_neg,Complex.ofReal_inv,mul_inv_cancel₀ nz]
  rw [factor,eq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (parameter ua))) (gap hu ua)) ?_
  have h : positivePart (u⁻¹) ≠ 0 := (positive (inv_pos.mpr hu)).ne'
  unfold positivePart at *
  exact_mod_cast h

end
end Ericksen.AppendixJ.Axial
