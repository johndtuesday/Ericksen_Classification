import AppendixJ.PlusJets

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ} {I : Ideal (Poly 7)}
    (c : Domain s u a) (loss : r s u a = -1) (inc : jets s u a ⊆ I)
include c loss inc

theorem first_square : X 5^2 ∈ I := by
  obtain ⟨q,h,v⟩ := specialize_jet c loss (basic s u a 156)
    ((Family.scalar c.first_cont).mul (Family.fixed (X 5^2))) (fun _ e => compare_first e)
  exact remove bot_le (inc h) v c.factors.1

theorem middle_squares (z : X 5 ∈ I) :
    X 1^2 ∈ I ∧ W^2 ∈ I ∧ W*X 4 ∈ I ∧ W*X 6 ∈ I := by
  have h (i : Fin 5) : middle a (gap s u) i ∈ I := by
    obtain ⟨q,h,v⟩ := specialize_jet c loss (basic s u a (five i))
      (middle_family (m := gap s u) c.nz i) (fun _ e => compare_middle e i)
    exact remove ((Ideal.span_singleton_le_iff_mem _).mpr z)
      (inc h) v (multiples_ne c.nz i)
  have zero (i : Fin 5) := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  simp only [middle,block_map] at zero
  obtain ⟨y,_,d,e,t⟩ := block_zero zero
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp y,
    cancel I c.data.hm (Ideal.Quotient.eq_zero_iff_mem.mp d),
    cancel I c.data.hm (Ideal.Quotient.eq_zero_iff_mem.mp e),
    cancel I (div_ne_zero c.data.hm c.nz) (Ideal.Quotient.eq_zero_iff_mem.mp t)⟩

theorem fourth_square (z : X 5 ∈ I) (y : X 1 ∈ I) (cut : X 6 ∈ I) : X 4^2 ∈ I := by
  obtain ⟨q,h,v⟩ := specialize_jet c loss (side_row s u a) (side_family s u c.nz)
    (fun _ e => compare_side e)
  have d := remove (stageTwo_le z y (middle_squares c loss inc z).2)
    (inc h) v c.factors.2
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [L,map_pow,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr cut,
    mul_zero,add_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr d

theorem ninth_square (le : lastIdeal ≤ I) : X 3^2 ∈ I := by
  have b : ContinuousAt (beta s u) a := by unfold beta ell; fun_prop
  obtain ⟨q,h,v⟩ := specialize_jet c loss (ninth_row s u a)
    ((Family.scalar b).mul (Family.fixed (X 3^2))) (fun _ e => compare_ninth e)
  exact remove le (inc h) v (beta_ne c)

theorem end_square (off : (s:ℂ) ≠ (u:ℂ)^2) (le : lastIdeal ≤ I) (z : X 3 ∈ I) :
    X 0^2 ∈ I := by
  obtain ⟨q,h,v⟩ := specialize_jet c loss (end_row s u a)
    ((Family.scalar (alpha_cont s u a)).mul (Family.fixed (X 0^2))) (fun _ e => compare_end e)
  exact remove (sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr z))
    (inc h) v (alpha_ne c loss off)

end
end Ericksen.AppendixJ.Plus
