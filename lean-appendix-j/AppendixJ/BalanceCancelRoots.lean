import AppendixJ.BalanceChamber

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

variable {v w x : ℂ} {D t G h : ℝ}

/-- The extra two w factors on the left contribute -h. One v
survives on the right. All cancellations use fixed nonzero factors. -/
theorem remove_off (hv : v ≠ 0) (hw : w ≠ 0) (eh : w^2 = -(h : ℂ))
    (e : (D : ℂ) * (v^6*w^8*x) = v^7*w^6*(t : ℂ)) :
    ((-h*D : ℝ) : ℂ)*x = v*(t : ℂ) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hv) (pow_ne_zero 6 hw))
  push_cast
  rw [← eh]
  linear_combination e

theorem remove_on (hv : v ≠ 0) (hw : w ≠ 0)
    (e : (D : ℂ) * (v^6*w^6*x) = v^6*w^6*(t : ℂ)) :
    (D : ℂ)*x = (t : ℂ) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hv) (pow_ne_zero 6 hw))
  linear_combination e

theorem denormalize {F : ℝ} {r : ℂ} (hd : D ≠ 0) (e : (D : ℂ)*x = r*(t : ℂ))
    (q : t*F = D*G) : x*(F : ℂ) = r*(G : ℂ) := by
  apply mul_left_cancel₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hd)
  rw [← mul_assoc,e,mul_assoc,← Complex.ofReal_mul,q,Complex.ofReal_mul,mul_left_comm]

theorem off_factor {s u : ℝ} (hs : s ≠ 0)
    (q : t*(u-1)^12 = -8053063680*h^12*u^6*(h-1)^17*s^6*(h*u+1)*poly s u) :
    t * (u^5*s^3*((1/s)*(u-1))^12) = (-h*(h^6*u^11*(h-1)^11*s^9)) *
      (8053063680*h^5*(h-1)^6*(h*u+1)*Jet.chamber (1/s-1) (u-1)) := by
  rw [chamber_eq s u hs] at q
  rw [mul_pow,div_pow]
  generalize h - 1 = H at q ⊢
  generalize u - 1 = U at q ⊢
  generalize Jet.chamber (1/s-1) U = P at q ⊢
  field_simp
  linear_combination u^5 * s^3 * q

theorem on_factor (u : ℝ)
    (q : t = -103079215104*u^12*(u+1)^16*Jet.shifted (u-1)) :
    t*u^24 = (u^36*(u+1)^14)*(-103079215104*(u+1)^2*Jet.shifted (u-1)) := by
  rw [q]
  generalize u + 1 = U
  ring

end
end Ericksen.AppendixJ.Balance
