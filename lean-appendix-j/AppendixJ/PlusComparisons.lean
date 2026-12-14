import AppendixJ.PlusOrdinary
import AppendixJ.PlusTargets

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {x y : P} {g h : Poly 7} {z : Fin 17 → Poly 7}
theorem scaled {d : ℂ} (v : agrees z x 2 g) :
    agrees z (C d*x) 2 (C d*g) := by
  refine ⟨Ideal.mul_mem_left _ _ v.1,?_,?_⟩
  · simpa only [Algebra.smul_def,algebraMap_eq] using
      (homogeneousSubmodule (Fin 7) ℂ 2).smul_mem d v.2.1
  · rw [map_mul,bind₁_C_right,← mul_sub]
    exact Ideal.mul_mem_left _ _ v.2.2

theorem difference (v : agrees z x 2 g) (w : agrees z y 2 h) :
    agrees z (x-y) 2 (g-h) := by
  refine ⟨Ideal.sub_mem _ v.1 w.1,(homogeneousSubmodule (Fin 7) ℂ 2).sub_mem v.2.1 w.2.1,?_⟩
  rw [map_sub,sub_sub_sub_comm]
  exact Ideal.sub_mem _ v.2.2 w.2.2

variable {s u : ℝ} {a : ℂ}

def matchJet (s u : ℝ) (a : ℂ) (f : P) (b : Poly 7) (I : Ideal (Poly 7)) :=
  ∃ q, agrees (tangent s u a) f 2 q ∧ q - b ∈ I

theorem compare_plane (c : Chart s u a) :
    matchJet s u a (ninthRow s u a) (C (beta s u a)*X 3^2) (stageThree a) := by
  obtain ⟨q,d⟩ := Pencil.nine c 0
  rw [ninth_eq c,← ninth_target c]
  refine ⟨_,difference (scaled (d.check 178 (Or.inl (by simp))))
    (scaled (d.check 55 (Or.inl (by simp)))),?_⟩
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ d.table.at178)
    (Ideal.mul_mem_left _ _ d.table.at55)

theorem compare_ninth (c : Chart s u a) :
    matchJet s u a (ninthRow s u a) (C (beta s u a)*X 3^2) lastIdeal := by
  obtain ⟨q,h,v⟩ := compare_plane c
  exact ⟨q,h,stage_in a v⟩

theorem compare_end (c : Chart s u a) :
    matchJet s u a (endRow s u a) (C (alpha s u a)*X 0^2) finalIdeal := by
  obtain ⟨q,d⟩ := Pencil.nine c 0
  rw [end_eq c]
  refine ⟨_,scaled (d.check 55 (Or.inl (by simp))),?_⟩
  have h : stageThree a ≤ finalIdeal := (stage_in a).trans le_sup_left
  have k := finalIdeal.add_mem (finalIdeal.mul_mem_left
    (C (weightB (gap s u) (ratio s u) a)) (h d.table.at55)) (end_target c)
  rwa [mul_sub,sub_add_sub_cancel] at k

theorem compare_side (c : Chart s u a) :
    matchJet s u a (side s u a) (C (nextFactor s u a)*L a^2) stageTwo := by
  obtain ⟨_,d⟩ := Pencil.nine c 0
  rw [side_eq]
  exact ⟨_,d.check 51 (Or.inl (by simp)),d.table.at51⟩

theorem compare_first (c : Chart s u a) :
    matchJet s u a (F s u a 156) (C (firstFactor s u a)*X 5^2) ⊥ := by
  obtain ⟨_,d⟩ := Pencil.nine c 0
  rw [← unmodified (Or.inl rfl)]
  exact ⟨_,d.check 156 (Or.inl (by simp)),by rw [d.table.at156,sub_self]; exact Ideal.zero_mem _⟩

theorem compare_middle (c : Chart s u a) (i : Fin 5) :
    matchJet s u a (F s u a (five i))
      (C (multiples a i)*middle a (gap s u) i) (Ideal.span {X 5}) := by
  obtain ⟨_,d⟩ := Pencil.nine c 0
  rw [← unmodified (Or.inr (Set.mem_range_self i))]
  exact ⟨_,d.check _ (Or.inr (Set.mem_range_self i)),d.table.middle i⟩

end
end Ericksen.AppendixJ.Plus
