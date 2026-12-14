import AppendixJ.PlusContact
import AppendixJ.SweepAmbient

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Third
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ
section
variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)
    (full : F.full) (pos : F.positive) (large : 3 < Algebra.trdeg ℂ A)
include full pos large

theorem finite_hit {a : ℂ} (nz : a ≠ 0) (hit : cylinderPoint a ∈ zeroLocus F.relations) :
    surviving (F.d 0/F.d 1) (F.d 2/F.d 1) (a^2) := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  letI := F.relations_prime
  rw [← (F.presentation full).trdeg_eq] at large
  rw [p,q]
  exact reduced_contact (Angle.of_real hs hu s1 u1 su) (Jet.normalized_le F p q) large nz hit

theorem line_hit {a b : ℂ} (cyl : F.cyl 2 a b) : direction a b ∈ lineSet F.d := by
  rw [lineSet,direction]
  split
  · exact infinity _ _
  rename_i nb
  rw [membership]
  exact or_iff_not_imp_left.mpr fun nz => finite_hit F full pos large nz (F.chart_hit cyl nb)

theorem axis_hit {m : Fin 3} {a b : ℂ} (cyl : F.cyl m a b) :
    mixing m a b ∈ axes F.d m := by
  fin_cases m
  · have h := line_hit (F.change true) (F.change_full true full)
      (F.positive_change true pos) large (F.first_axis cyl)
    rw [direction_neg] at h
    exact h
  · have h := line_hit ((F.change false).change true)
      ((F.change false).change_full true (F.change_full false full))
      ((F.change false).positive_change true (F.positive_change false pos)) large
      ((F.change false).first_axis (F.second_axis cyl))
    rw [direction_neg] at h
    exact h
  · exact line_hit F full pos large cyl

end

section
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) {m : Fin 3} {a b : ℂ}
include H hs hu lo co q

theorem through_point (hit : cylinderState m a b ∈ zeroLocus I)
    (off : Third.mixing m a b ∉ axes ![(s:ℂ),1,(u:ℂ)] m) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  letI := q.1.1
  let F := H.frameOn hs hu lo co q large
  have pos : F.positive := by
    intro i
    fin_cases i
    · exact ⟨s,zero_lt_one.trans hs,rfl⟩
    · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
    · exact ⟨u,hu,rfl⟩
  exact off (axis_hit F (H.full_frame hs hu lo co q large) pos large
    (Third.component_orbit H hs hu lo co q large hit))

end

theorem reduce_hit {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0)
    (hit : cylinderState m a b ∈ zeroLocus I) :
    ∃ x ∈ samples ![(s:ℂ),1,(u:ℂ)], x ∈ zeroLocus I := by
  have e : Third.mixing m a b ∈ axes ![(s:ℂ),1,(u:ℂ)] m := by
    by_contra off
    exact (not_le_of_gt large) (through_point H hs hu lo co q hit off)
  exact Radix.at_sample (S := axes ![(s:ℂ),1,(u:ℂ)]) (H.component_stable q).split_weight nz hit e


end
end Ericksen.AppendixJ.Plus
