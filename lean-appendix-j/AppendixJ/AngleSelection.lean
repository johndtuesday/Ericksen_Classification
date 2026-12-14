import AppendixJ.AngleObstruction
import AppendixJ.AngleCollision

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {s u : ℂ}

/-- The two extra pivots cannot both fail. Eliminating b gives the
sum u(s−1)² + 2s(u−1)² + 2(s−u)², strictly positive on this spectrum. -/
theorem pivot_cover {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (x1 : x ≠ 1) (b : ℂ) :
    (tilt x y).eval b ≠ 0 ∨ (alt x y).eval b ≠ 0 := by
  by_contra! h
  obtain ⟨t,v⟩ := h
  simp only [tilt,alt,eval_step,eval_C] at t v
  have pos : 0 < y*(x-1)^2 + 2*x*(y-1)^2 + 2*(x-y)^2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr x1))) (by positivity)) (by positivity)
  have zero : (y:ℂ)*(x-1)^2 + 2*x*(y-1)^2 + 2*(x-y)^2 = 0 := by
    linear_combination
      ((x:ℂ)*((x-y)*b-(y-1)) + (x^2+3*x*y-3*x-y : ℂ))*t - ((x:ℂ)-y)*v
  exact pos.ne' (by exact_mod_cast zero)

def success (s u a : ℂ) : Prop :=
  regular s u (a^2) ∧ ((tilt s u).eval (a^2) ≠ 0 ∨ (alt s u).eval (a^2) ≠ 0) ∧
  ∀ x t : ℂ, x^2 + conicB s u (a^2)*x*t + conicC s u (a^2)*t^2 = 0 →
    t^2*(x+slope s u (a^2)*t) = 0 → x = 0 ∧ t = 0

theorem success_of_not_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y) {a : ℂ}
    (off : some a ∉ exceptionalAngles (exceptional x y)) : success x y a := by
  have h := of_real hx hy x1 y1 xy
  rw [mem_exceptionalAngles _ h.exceptional_ne] at off
  simp only [exceptional,reduced,eval_mul,mul_eq_zero,not_or] at off
  obtain ⟨an,⟨cn,fn'⟩,en⟩ := off
  have reg : regular x y (a^2) := ⟨pow_ne_zero _ an,cn⟩
  refine ⟨reg,pivot_cover hx hy x1 _, fun _ _ q c => conic_cubic_isolation q c ?_⟩
  exact fun bad => ((obstruction_zero h reg).mp bad).elim en fn'

/-- The degree-fifteen list requires a separate argument on E₃. -/
theorem after_cubic {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y) {a : ℂ}
    (off : some a ∉ exceptionalAngles (reduced x y)) :
    success x y a ∨ (E3 x y).eval (a^2) = 0 := by
  have h := of_real hx hy x1 y1 xy
  rw [mem_exceptionalAngles _ h.reduced_ne] at off
  by_cases e : (E3 x y).eval (a^2) = 0
  · exact Or.inr e
  left
  apply success_of_not_mem hx hy x1 y1 xy
  rw [mem_exceptionalAngles _ h.exceptional_ne]
  simpa [exceptional,eval_mul,e] using off

/-- Uniform exceptional sets on each labeled line. -/
theorem two_counts {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y) :
    ∃ S T : Finset (Option ℂ), S.card ≤ 38 ∧ T.card ≤ 32 ∧
      (∀ a, some a ∉ S → success x y a) ∧
      (∀ a, some a ∉ T → success x y a ∨ (E3 x y).eval (a^2) = 0) :=
  ⟨_,_, (of_real hx hy x1 y1 xy).angle_counts.1,(of_real hx hy x1 y1 xy).angle_counts.2,
    fun _ => success_of_not_mem hx hy x1 y1 xy,fun _ => after_cubic hx hy x1 y1 xy⟩

end
end Ericksen.AppendixJ.Angle
