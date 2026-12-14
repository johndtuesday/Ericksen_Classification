import AppendixJ.BalanceBinary

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 12000

def nX (m p a : ℂ) :=
  (9*a^8*m*p^4 + 9*a^8*m*p^3 + 9*a^8*p^4 + 12*a^8*p^3 + 3*a^6*m^2*p^4 + 3*a^6*m^2*p^3 +
    3*a^6*m*p^4 - 4*a^6*m*p^3 - 11*a^6*m*p^2 - 11*a^6*p^3 - 18*a^6*p^2 - 16*a^4*m^2*p^3 -
    17*a^4*m^2*p^2 - 17*a^4*m*p^3 - 31*a^4*m*p^2 - 5*a^4*m*p - 5*a^4*p^2 - 11*a^2*m^2*p^2 -
    7*a^2*m^2*p - 7*a^2*m*p^2 - a^2*m - a^2*p - 2*a^2 - 3*m^2 - 3*m*p - 6*m)

def nY (m p a : ℂ) :=
  (3*a^4*m*p^3 + 3*a^4*m*p^2 + 3*a^4*p^3 - 12*a^4*p^2 - 71*a^2*m*p^2 + 6*a^2*p - 48*m*p + m + p
    + 2)

def nZ (m p a : ℂ) :=
  (3*a^6*m*p^4 + 3*a^6*m*p^3 + 3*a^6*p^4 + 4*a^6*p^3 - 10*a^4*m*p^3 - 11*a^4*m*p^2 - 11*a^4*p^3
    - 14*a^4*p^2 - 9*a^2*m*p^2 - 7*a^2*m*p - 7*a^2*p^2 - 4*a^2*p - m - p - 2)

variable {m p a : ℂ}

/-- Two polynomial identities suffice to divide the last binary row. -/
theorem off_numerator (m p a : ℂ) :
    nX m p a - nY m p a * head m p a =
      64*m*p*(a^2*p+1)*head m p a + 8*p*num m p a := by
  unfold nX nY head num
  ring

theorem rise_numerator (m p a : ℂ) :
    (a^2*p-1)*nX m p a - nZ m p a * head m p a =
      16*a^2*p*(p+1)*(m+1)*(a^2*p+1)*(p*a^4-m) := by
  unfold nX nZ head
  ring

theorem coeffX (m p a : ℂ) :
    xxx m p a = -(p+1)*nX m p a/(2*a*p*(m+1)^2*(a^2*p-1)*(a^2*p+1)) := rfl
theorem coeffY (m p a : ℂ) :
    xxt m p a = -(p+1)*nY m p a/(a*p*(m+1)*(a^2*p-1)) := rfl
theorem coeffZ (m p a : ℂ) :
    xtt m p a = -nZ m p a/(2*a^3*p*(m+1)*(a^2*p-1)) := rfl

theorem last_offset (h : Domain m p a) :
    xxt m p a - B m p a * xxx m p a =
      2*m/(m+1)*column0 m p a 5 + offset m p a := by
  have e := off_numerator m p a
  rw [coeffX,coeffY,show nX m p a = _ from (sub_eq_iff_eq_add.mp e)]
  change _ = 2*m/(m+1)*(32*(p+1)*(a^2*p+1)/(a*(a^2*p-1))) + _
  unfold B offset factor
  have hn := h.lead
  have hr := h.minus
  have hg := h.plus
  generalize head m p a = H at hn ⊢
  generalize a^2*p-1 = r at hr ⊢
  generalize a^2*p+1 = g at hg ⊢
  generalize nY m p a = Y
  generalize num m p a = N
  field_simp (config := {maxDischargeDepth := 40}) [h.hm,h.hp,h.jm,h.ha,hr,hg,hn]
  ring

theorem last_rise (h : Domain m p a) :
    xtt m p a - C m p a * xxx m p a = rise m p a := by
  have e := rise_numerator m p a
  have ex := (eq_div_iff h.minus).mpr ((mul_comm _ _).trans (sub_eq_iff_eq_add.mp e))
  rw [coeffX,coeffZ,ex]
  unfold C rise factor
  have hn := h.lead
  have hr := h.minus
  have hg := h.plus
  generalize head m p a = H at hn ⊢
  generalize a^2*p-1 = r at hr ⊢
  generalize a^2*p+1 = g at hg ⊢
  generalize nZ m p a = Z
  field_simp (config := {maxDischargeDepth := 40}) [h.hm,h.hp,h.jm,h.jp,h.ha,hr,hg,hn]
  ring

end
end Ericksen.AppendixJ.Balance
