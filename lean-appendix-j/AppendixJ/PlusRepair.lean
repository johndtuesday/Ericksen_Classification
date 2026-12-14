import AppendixJ.PlusResidual
import AppendixJ.PlusOrdinary
import AppendixJ.PlusSolve

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

/-- The uncorrected row 55 replaces the one missing first-order condition. -/
def enlarged (s u : ℝ) (a : ℂ) :=
  (pivotIdeal s u a ⊔ vars 17^2) ⊔ Ideal.span {F s u a 55}

theorem small_repair (c : Domain s u a) : repair s u a ∈ vars 17^2 := by
  apply (repair_family s u a).ideal
  filter_upwards [c.near] with t h
  have nz : r s u t+1 ≠ 0 := h.plus
  apply ((Section.vars 17^2).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr nz).map C)).mp
  rw [identity]
  have e := residual_small (s := s) (u := u) (a := t)
    ⟨h.spec,h.nz,h.minus⟩ (Normal.full_trace h.spec)
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (end_high h)) (Ideal.mul_mem_left _ _ e)

theorem keep40 (s u : ℝ) (a : ℂ) : F s u a 40 ∈ enlarged s u a := by
  have q := cut_error s u a 40
  have le : pivotIdeal s u a ≤ enlarged s u a := le_sup_left.trans le_sup_left
  have inc : cuts ≤ pivotIdeal s u a := le_sup_right
  have h : raw s u a 40 ∈ pivotIdeal s u a := selected_mem s u a 3
  exact le (by simpa only [sub_add_cancel] using (pivotIdeal s u a).add_mem (inc q) h)

theorem recover (c : Domain s u a) (loss : r s u a = -1) :
    deficit (ratio s u) a ∈ enlarged s u a := by
  have z : F s u a 55 ∈ enlarged s u a :=
    (show Ideal.span {F s u a 55} ≤ enlarged s u a from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _))
  have le : vars 17^2 ≤ enlarged s u a := le_sup_right.trans le_sup_left
  have n : numerator (ratio s u*a^2) ≠ 0 := by
    change numerator (r s u a) ≠ 0
    rw [loss]; norm_num [numerator]
  have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num)
    c.data.hm) c.data.jp) n
  apply ((enlarged s u a).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr nz).map C)).mp
  have h := le (small_repair c)
  unfold repair at h
  dsimp only at h
  have g := (enlarged s u a).sub_mem
    (Ideal.sub_mem _ (Ideal.mul_mem_left _ (C (ratio s u*k (gap s u) (ratio s u) a)) z)
      (Ideal.mul_mem_left _ (C (ratio s u*gap s u*(ratio s u+1)*(6*(ratio s u*a^2)+2))) (keep40 s u a))) h
  rwa [sub_sub_cancel] at g

end
end Ericksen.AppendixJ.Plus
