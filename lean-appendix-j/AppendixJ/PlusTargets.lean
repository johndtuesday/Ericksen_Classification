import AppendixJ.PlusFactors
import AppendixJ.PlusScalars

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u a : ℂ}

def lastIdeal : Ideal (Poly 7) := Ideal.span {X 5,X 1,X 4,X 2,X 6}
def finalIdeal : Ideal (Poly 7) := lastIdeal ⊔ Ideal.span {X 3}

theorem stage_in (a : ℂ) : stageThree a ≤ lastIdeal := by
  have h : X 6 ∈ lastIdeal := Ideal.subset_span (by simp)
  apply stageThree_le (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ h)
  · exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ h)

def alpha (s u a : ℂ) :=
  ell (gap s u) (ratio s u) a * (3*(Angle.D s u).eval (a^2) / ((s-1)*(s-u)))

def beta (s u a : ℂ) := 48*ell (gap s u) (ratio s u) a

theorem alpha_cont (s u a : ℂ) : ContinuousAt (alpha s u) a := by
  have d : ContinuousAt (fun t : ℂ => (Angle.D s u).eval (t^2)) a :=
    (Angle.D s u).continuous.continuousAt.comp (continuousAt_id.pow 2)
  unfold alpha ell
  exact ContinuousAt.mul (by fun_prop) ((continuousAt_const.mul d).div_const _)

theorem alpha_ne (c : Domain s u a) (loss : r s u a = -1) (off : s ≠ u^2) :
    alpha s u a ≠ 0 := by
  rw [alpha,head_identity c loss]
  exact mul_ne_zero c.ell_ne (div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr off))
    (mul_ne_zero c.spec.s0 (sub_ne_zero.mpr c.spec.u1)))

theorem beta_ne (c : Domain s u a) : beta s u a ≠ 0 :=
  mul_ne_zero (by norm_num) c.ell_ne

theorem ninth_target (c : Chart s u a) :
    C (ell (gap s u) (ratio s u) a)*row178 s u a -
    C (mu (gap s u) (ratio s u) a)*row55 s u a =
    C (beta s u a)*X 3^2 := by
  obtain ⟨e,g⟩ := scale_pair c
  rw [beta,← e,← g]
  have h := congrArg (fun x => C (k (gap s u) (ratio s u) a)*x) (pencil_difference c)
  simp only [map_mul] at h ⊢
  linear_combination h

theorem end_scalar (c : Chart s u a) :
    weightB (gap s u) (ratio s u) a * lead s u a * headCoeff s u a = alpha s u a := by
  rw [alpha,← (scale_pair c).1,weightB,headCoeff]
  have plus : r s u a+1 ≠ 0 := c.plus
  change k _ _ _ * (r s u a+1) * _ * _ = _
  field_simp [plus,sub_ne_zero.mpr c.spec.s1,sub_ne_zero.mpr c.spec.su]
  ring

theorem end_target (c : Chart s u a) :
    C (weightB (gap s u) (ratio s u) a)*row55 s u a -
      C (alpha s u a)*X 0^2 ∈ finalIdeal := by
  have h : X 6 ∈ finalIdeal := (show lastIdeal ≤ finalIdeal from le_sup_left)
    (Ideal.subset_span (by simp))
  have g : X 3 ∈ finalIdeal := (show Ideal.span {X 3} ≤ finalIdeal from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))
  rw [← end_scalar c,row55,pencil]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp only [map_sub,map_add,map_mul,map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr h,
    Ideal.Quotient.eq_zero_iff_mem.mpr g]
  ring

end
end Ericksen.AppendixJ.Plus
