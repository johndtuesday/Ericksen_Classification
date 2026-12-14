import AppendixJ.PlusSpecialize
import AppendixJ.SweepIdeal
import AppendixJ.PivotGraph

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {s u a : ℂ}

/-- Keep the negative divisor invertible throughout. -/
structure Domain (s u a : ℂ) : Prop where
  spec : Angle.Simple s u
  nz : a ≠ 0
  minus : ratio s u*a^2-1 ≠ 0

theorem Domain.near (c : Domain s u a) : ∀ᶠ t in 𝓝[≠] a, Chart s u t := by
  have q : ContinuousAt (fun t : ℂ => ratio s u*t^2-1) a := by fun_prop
  have w : ContinuousAt (fun t : ℂ => ratio s u*t^2+1) a := by fun_prop
  have nz : a ≠ -a := by intro e; apply c.nz; linear_combination e / 2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuousAt_id.eventually_ne c.nz),mem_nhdsWithin_of_mem_nhds
    (continuousAt_id.eventually_ne nz),mem_nhdsWithin_of_mem_nhds
    (q.eventually_ne c.minus),mem_nhdsWithin_of_mem_nhds
    (show ∀ᶠ t in 𝓝 a, ratio s u*a^2+1 ≠ 0 → ratio s u*t^2+1 ≠ 0 from by
      by_cases h : ratio s u*a^2+1 ≠ 0
      · exact (w.eventually_ne h).mono fun _ b _ => b
      · exact Eventually.of_forall fun _ b => (h b).elim)]
      with t ta tn neg m h
  refine ⟨c.spec,tn,fun bad => ?_,m⟩
  have e := not_ne_iff.mp (mt h (not_not.mpr bad))
  have p : ratio s u ≠ 0 := by intro z; simp [z] at e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ p
    (show ratio s u*t^2 = ratio s u*a^2 by linear_combination bad-e))).elim ta neg

theorem raw_family (s u : ℝ) (a : ℂ) (i : Fin 214) :
    Family a (fun t => raw s u t i) := by
  apply Family.substitute (x := fun t i => X i + C (cylinderPoint t i))
  intro j
  apply Family.add (Family.fixed _)
  exact Family.scalar (cylinderPolynomials j).continuous.continuousAt

/-- Impose z₁₅ = 0 and keep exactly the six paper coordinates in order. -/
def six : Fin 7 → Poly 6 := ![X 5,X 0,X 3,X 1,X 4,X 2,0]

theorem linear_six (i : Fin 7) : (six i).IsHomogeneous 1 := by
  fin_cases i
  any_goals exact isHomogeneous_X ℂ _
  exact isHomogeneous_zero _ ℂ _

theorem quad_six {q : Poly 7} (h : q.IsHomogeneous 2) :
    (bind₁ six q).IsHomogeneous 2 := by
  rw [← aeval_eq_bind₁]
  exact h.aeval six linear_six

theorem Domain.tangent_family (c : Domain s u a) (i : Fin 17) :
    Family a (fun t => tangent s u t i) := by
  have v : a^2 ≠ 0 := pow_ne_zero 2 c.nz
  have m := c.minus
  have w : 2*(ratio s u*a^2-1) ≠ 0 := mul_ne_zero two_ne_zero c.minus
  fin_cases i <;> simp [tangent,linear]
  all_goals
    repeat' first | exact Family.fixed _ | apply Family.scalar; fun_prop (disch := assumption) | apply Family.mul | apply Family.neg | apply Family.add
end
end Ericksen.AppendixJ.Plus
