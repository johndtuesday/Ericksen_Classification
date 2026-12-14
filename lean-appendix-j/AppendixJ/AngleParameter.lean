import AppendixJ.AngleObstruction

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 3200000
variable {s u b : ℂ}

def leftFactor (s b : ℂ) := 3*s*b^2-s*b+b-3
def rightFactor (s b : ℂ) := 3*s*b^2+s*b-b-3

/-- The two coefficients cannot vanish together. This proves the
no-loss assertion without a resultant computation. -/
theorem disjoint (nz : s ≠ 0) (one : s ≠ 1)
    (l : (s*b+1)*leftFactor s b = 0) (r : s*(b+1)*rightFactor s b = 0) : False := by
  unfold leftFactor at l
  unfold rightFactor at r
  have bb : b ≠ 0 := by
    intro z
    subst b
    norm_num at l
  have both (t : s*b+1 = 0) (k : b+1 = 0) : False := by
    apply one
    linear_combination s*k-t
  rcases mul_eq_zero.mp l with f | f <;>
    rcases mul_eq_zero.mp r with g | g
  · exact both f ((mul_eq_zero.mp g).resolve_left nz)
  · apply both f
    linear_combination ((3*b+1)*f-g)/4
  · have k := (mul_eq_zero.mp g).resolve_left nz
    apply one
    linear_combination (f-(3*s*b-4*s+1)*k)/4
  · apply mul_ne_zero (sub_ne_zero.mpr one) bb
    linear_combination (g-f)/2

theorem parameter_factors (h : Simple s u) (e : (E3 s u).eval b = 0) :
    (s*b+1)*leftFactor s b ≠ 0 ∧ s*(b+1)*rightFactor s b ≠ 0 := by
  have eq : u*((s*b+1)*leftFactor s b) = s*(b+1)*rightFactor s b := by
    unfold leftFactor rightFactor
    linear_combination 3*e - parameter_identity s u b
  constructor
  · intro l
    exact disjoint h.s0 h.s1 l (eq.symm.trans (by rw [l,mul_zero]))
  · intro r
    exact disjoint h.s0 h.s1 ((mul_eq_zero.mp (eq.trans r)).resolve_left h.u0) r

theorem parameter_iff (h : Simple s u) :
    (E3 s u).eval b = 0 ↔ (s*b+1)*leftFactor s b ≠ 0 ∧
      u = s*(b+1)*rightFactor s b / ((s*b+1)*leftFactor s b) := by
  constructor
  · intro e
    have k := (parameter_factors h e).1
    refine ⟨k,(eq_div_iff k).mpr ?_⟩
    unfold leftFactor rightFactor
    linear_combination 3*e - parameter_identity s u b
  · rintro ⟨k,r⟩
    have eq := (eq_div_iff k).mp r
    unfold leftFactor rightFactor at eq
    linear_combination (parameter_identity s u b + eq)/3

theorem parameter_slope (h : Simple s u) (e : (E3 s u).eval b = 0)
    (dn : (D s u).eval b ≠ 0) :
    conicB s u b = 2*(2*(s*b+1)/rightFactor s b) := by
  have rn := right_ne_zero_of_mul (parameter_factors h e).2
  have eq : (s-1)*(gp s u).eval b*rightFactor s b-6*(s*b+1)*(D s u).eval b =
      (-3*s+6*u-3)*(E3 s u).eval b := by
    simp only [gp,D,H,E3,rightFactor,eval_step,eval_C]
    ring
  rw [e,mul_zero] at eq
  unfold conicB
  field_simp [dn,rn]
  linear_combination 2*eq

theorem parameter_square (h : Simple s u) (good : regular s u b)
    (e : (E3 s u).eval b = 0) :
    slope s u b = 2*(s*b+1)/rightFactor s b ∧
      ∀ x t : ℂ, x^2+conicB s u b*x*t+conicC s u b*t^2 = (x+slope s u b*t)^2 := by
  have disc := (double_root h good).mpr e
  have root := (obstruction_zero h good).mpr (Or.inl e)
  have eq : conicB s u b = 2*slope s u b := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    linear_combination disc + 4*root
  constructor
  · have dn := (regular_iff.mp good).2.2.2.2.1
    linear_combination (parameter_slope h e dn - eq)/2
  · intro x t
    rw [eq] at root ⊢
    linear_combination t^2*root

end
end Ericksen.AppendixJ.Angle
