import AppendixJ.ThirdExchange
import AppendixJ.ThirdSwap
import AppendixJ.JetComponents

namespace Ericksen.AppendixJ.Third
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The one-chart implication used below. We will discharge this
from the coframe computation in ThirdOrdinary. -/
def OneChart : Prop :=
  ∀ ⦃s u : ℝ⦄, Angle.Simple s u → ∀ (I : Ideal P) [I.IsPrime],
    Jet.finiteIdeal (Jet.ascending s u) ≤ I → 3 < Algebra.trdeg ℂ (P ⧸ I) →
    ∀ a : ℂ, a ≠ 0 → cylinderPoint a ∈ zeroLocus I → a^2 ∈ candidates s u

/-- The point at infinity is represented by none. -/
def direction (a b : ℂ) : Option ℂ := if b = 0 then none else some (a/b)

def exceptions (d : Fin 3 → ℂ) :=
  exceptionalAngles (Angle.exceptional (d 0 / d 1) (d 2 / d 1))

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem exceptions_card (pos : F.positive) :
    (exceptions F.d).card ≤ 38 := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  rw [exceptions,p,q]
  exact (Angle.of_real hs hu s1 u1 su).angle_counts.1

theorem swap_ratio :
    (F.change false).d 0 / (F.change false).d 1 = (F.d 0 / F.d 1)⁻¹ ∧
    (F.change false).d 2 / (F.change false).d 1 = (F.d 2 / F.d 1) / (F.d 0 / F.d 1) := by
  change F.d 1 / F.d 0 = _ ∧ F.d 2 / F.d 0 = _
  rw [inv_div,div_div_div_cancel_right₀ F.simple.b]
  exact ⟨rfl,rfl⟩

variable [IsDomain A]

theorem forced_root (test : OneChart) (full : F.full) (pos : F.positive)
    (large : 3 < Algebra.trdeg ℂ A) {t : ℂ} (nz : t ≠ 0)
    (hit : cylinderPoint t ∈ zeroLocus F.relations) :
    (remaining (F.d 0 / F.d 1) (F.d 2 / F.d 1)).eval (t^2) = 0 := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  letI := F.relations_prime
  rw [← (F.presentation full).trdeg_eq] at large
  rw [p,q]
  have spec := Angle.of_real hs hu s1 u1 su
  exact (member spec).mp (test spec _ (Jet.normalized_le F p q) large t nz hit)

/-- Both choices of planar labels use the same independent cut.
The common degree-eighteen list suffices in the original chart. -/
theorem two_orders (test : OneChart) (full : F.full) (pos : F.positive)
    (large : 3 < Algebra.trdeg ℂ A) {a b : ℂ} (cyl : F.cyl 2 a b) :
    direction a b ∈ exceptions F.d := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  have spec := Angle.of_real hs hu s1 u1 su
  rw [exceptions,p,q,direction]
  split
  · simp [exceptionalAngles]
  rename_i nb
  rw [mem_exceptionalAngles _ spec.exceptional_ne]
  by_cases ha : a = 0
  · left; simp [ha]
  right
  have n := div_ne_zero ha nb
  have nz := pow_ne_zero 2 n
  rcases swap_cover hs hu s1 nz with h | k
  · have z := forced_root F test full pos large n (F.chart_hit cyl nb)
    rw [p,q,remaining,Polynomial.eval_mul] at z
    exact (mul_eq_zero.mp z).resolve_right h
  · have z := forced_root (F.change false) test (F.change_full false full)
      (F.positive_change false pos) large (div_ne_zero (neg_ne_zero.mpr nb) (neg_ne_zero.mpr ha))
        ((F.change false).chart_hit (F.exchange cyl) (neg_ne_zero.mpr ha))
    rw [(swap_ratio F).1,(swap_ratio F).2,p,q,neg_div_neg_eq,← inv_div a b,inv_pow,
      remaining,Polynomial.eval_mul] at z
    exact (exchange_exceptional spec.s0 nz _).mp ((mul_eq_zero.mp z).resolve_right k)

end
end Ericksen.AppendixJ.Third
