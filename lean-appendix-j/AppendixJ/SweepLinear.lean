import AppendixJ.SweepIdeal
import AppendixJ.NormalIteration

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Pivot Jet Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

def equations (s u : ℝ) := firstList (ascending s u)
def system (s u : ℝ) (a : ℂ) := lineIdeal a (equations s u)

theorem nearby {s u a : ℂ} (c : Chart s u a) :
    ∀ᶠ t in 𝓝 (0:ℂ), Chart s u (a+t) := by
  have n : ContinuousAt (fun t : ℂ => a+t) 0 := by fun_prop
  have p : ContinuousAt (fun t : ℂ => ratio s u*(a+t)^2+1) 0 := by fun_prop
  have m : ContinuousAt (fun t : ℂ => ratio s u*(a+t)^2-1) 0 := by fun_prop
  filter_upwards [n.eventually_ne (by simpa using c.nz : a+0 ≠ 0),
    p.eventually_ne (by simpa using c.plus : ratio s u*(a+0)^2+1 ≠ 0),
    m.eventually_ne (by simpa using c.minus : ratio s u*(a+0)^2-1 ≠ 0)]
    with t ht h₁ h₂
  exact ⟨c.spec,ht,h₁,h₂⟩

variable {s u : ℝ} {a : ℂ} (c : Chart s u a)
include c

theorem pivot_center (j : Fin 7) : bind₁ cut (raw s u a (selected j)) ∈ vars 17 := by
  have d (i : Fin 17) : cut i - aeval freeSeven (tangent s u a i) ∈ vars 17 :=
    transverse_le (transverse.sub_mem (cut_mem i) (centered_eval free_normal (centered _ _ _ i)))
  have near := polynomial_readings_congr _ _ _ d (raw s u a (selected j))
  have h := order_eval free_normal ((Normal.initial c).raw_order c j)
  rw [aeval_bind₁,pow_two] at h
  rw [aeval_eq_bind₁] at near
  simpa only [sub_add_cancel] using
    (vars 17).add_mem near (transverse_le (Ideal.mul_le_left h))

theorem linear_vanish (j : Fin 7) :
    bind₁ cut (raw s u a (selected j)) ∈ system s u a ⊔ vars 17 * transverse := by
  have k := lift_row (from_ambient a (equations s u) (selected j))
  have h := k.central (d := 1) (by
    filter_upwards [nearby c] with t ht
    rw [pow_one]
    exact pivot_center ht j)
  rw [pow_one,transverse_eq,add_zero] at h
  exact h

theorem push_linear :
    pivotIdeal s u a ⊔ vars 17^2 ≤
      Ideal.comap (bind₁ cut) (system s u a ⊔ vars 17 * transverse) := by
  refine sup_le (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) ?_
  · rintro _ ⟨i,rfl⟩
    exact linear_vanish c i
  · rintro _ (rfl|rfl|rfl) <;> simp [Ideal.mem_comap,cut]
  · intro f hf
    have h := order_eval cut_mem hf
    rw [aeval_eq_bind₁,pow_two] at h
    exact (show transverse*transverse ≤ system s u a ⊔ vars 17 * transverse from
      (mul_le_mul' transverse_le le_rfl).trans le_sup_right) h

/-- The graph equation with the longitudinal parameter retained.
One more free coordinate is killed by the added cut z₂ = 0. -/
theorem graph (i : Fin 17) :
    cut i - aeval freeSeven (tangent s u a i) ∈ system s u a ⊔ vars 17 * transverse := by
  let p := tangent s u a i
  have k : bind₁ cut (X i - bind₁ (X ∘ collisionSlots.free) p) ∈
      system s u a ⊔ vars 17 * transverse :=
    push_linear c (linear_terms c (Normal.full_trace c.spec) i)
  have e : (fun j => bind₁ cut ((X ∘ collisionSlots.free) j)) = cut ∘ collisionSlots.free :=
    funext fun j => bind₁_X_right cut _
  rw [map_sub,bind₁_X_right,bind₁_bind₁,e,← aeval_eq_bind₁] at k
  have n : aeval (cut ∘ collisionSlots.free) p - aeval freeSeven p ∈ system s u a :=
    polynomial_readings_congr _ _ _ (same_free a (equations s u)) p
  have r : system s u a ≤ system s u a ⊔ vars 17 * transverse := le_sup_left
  have t := (system s u a ⊔ vars 17 * transverse).add_mem k (r n)
  rw [sub_add_sub_cancel] at t
  exact t

theorem solved_rows (i : Fin 7) :
    germ (system s u a ⊔ (Ideal.span (Set.range freeSix) ⊔ vars 17 * transverse))
      (normal (ordinarySolvedSlots i)) := by
  let j := ordinarySolvedSlots i
  let R := Ideal.span (Set.range freeSix)
  let H := system s u a ⊔ (R ⊔ vars 17 * transverse)
  have h : system s u a ⊔ vars 17 * transverse ≤ H :=
    sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have r : R ≤ H := le_sup_left.trans le_sup_right
  apply unit_germ
  rw [← solved]
  simpa only [sub_add_cancel] using H.add_mem (h (graph c j))
    (r (centered_eval free_mem (centered s u a j)))

end
end Ericksen.AppendixJ.Sweep
