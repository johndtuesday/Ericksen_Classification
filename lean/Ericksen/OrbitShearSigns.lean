import Ericksen.PhaseSystem

namespace Ericksen.OneTwist
noncomputable section

/-- Eliminating the actual commuting mixed jets gives both square identities
without dividing by any first derivative. The entries are logarithmic partials. -/
theorem orbit_squares {ux vx ut vt uxt vxt : ℝ}
    (mixed : vxt = ux*vt - (ut+2*vt)*vx)
    (first : uxt*vx + ux*vxt = (-2*ut-6*vt)*(ux*vx))
    (second : (uxt+vxt)*vt + (ut+vt)*vxt = (2*ux-4*vx)*((ut+vt)*vt)) :
    (ux*vt+ut*vx)^2 + 4*(ux*vx)*vt^2 = 0 ∧
    (ux*vt+(ut+2*vt)*vx)^2 - 4*((ut+vt)*vt)*vx^2 = 0 := by
  constructor <;> linear_combination vt*first - vx*second -
    (ux*vt-(ut+2*vt)*vx)*mixed

/-- Opposite signs forced by the two squares contradict k − ℓ = 1 for every
ordering of the three distinct stretches. Both scale factors are positive. -/
theorem orbit_sign_exclusion {ux vx ut vt uxt vxt k ℓ a b : ℝ}
    (gap : k-ℓ=1) (hk : k≠0) (hl : ℓ≠0) (ha : 0<a) (hb : 0<b)
    (xrate : ux*vx=k*a) (trate : (ut+vt)*vt=ℓ*b)
    (mixed : vxt = ux*vt - (ut+2*vt)*vx)
    (first : uxt*vx + ux*vxt = (-2*ut-6*vt)*(ux*vx))
    (second : (uxt+vxt)*vt + (ut+vt)*vxt = (2*ux-4*vx)*((ut+vt)*vt)) : False := by
  obtain ⟨sx,st⟩ := orbit_squares mixed first second
  have vx0 : vx ≠ 0 := by intro h; rw [h,mul_zero] at xrate; exact mul_ne_zero hk ha.ne' xrate.symm
  have vt0 : vt ≠ 0 := by intro h; rw [h,mul_zero] at trate; exact mul_ne_zero hl hb.ne' trate.symm
  have kn : k ≤ 0 := by
    by_contra! pos
    rw [xrate] at sx
    have := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (mul_pos pos ha)) (sq_pos_of_ne_zero vt0)
    nlinarith only [sx,this,sq_nonneg (ux*vt+ut*vx)]
  have lp : 0 ≤ ℓ := by
    by_contra! neg
    rw [trate] at st
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<4)
      (mul_neg_of_neg_of_pos neg hb)) (sq_pos_of_ne_zero vx0)
    nlinarith only [st,this,sq_nonneg (ux*vt+(ut+2*vt)*vx)]
  linarith

end
end Ericksen.OneTwist
