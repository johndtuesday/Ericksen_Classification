import AppendixJ.ExactCount
import AppendixJ.ExactTasks
import AppendixJ.PlusLines

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Third Section Jet
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ

section
variable {s u : ℝ} {a : ℂ} {I : Ideal P} [I.IsPrime]
    (spec : Angle.Simple s u) (pos : 0 < s) (inc : finiteIdeal (ascending s u) ≤ I)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
include spec pos inc large

/-- Use both negative sections. The second is needed only at the
geometric progression, in a chart with squared angle different from 11. -/
theorem last_contact (nz : a ≠ 0) (good : a^2 ≠ 11)
    (hit : cylinderPoint a ∈ zeroLocus I) : surviving s u (a^2) := by
  rcases Plus.reduced_contact spec inc large nz hit with e | h
  · exfalso
    have out := Third.separation spec inc large
    apply not_le_of_gt large
    by_cases on : s = u^2
    · exact section_component_bound I a hit minusCollisionSection out
        ((negative_progression spec on e good).rows inc hit)
    exact section_component_bound I a hit minusSection out ((negative spec pos on e).rows inc hit)
  exact h

end

section
variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)
    (full : F.full) (pos : F.positive) (large : 3 < Algebra.trdeg ℂ A)
include full pos large

theorem finite_hit {a : ℂ} (nz : a ≠ 0) (good : a^2 ≠ 11)
    (hit : cylinderPoint a ∈ zeroLocus F.relations) :
    surviving (F.d 0/F.d 1) (F.d 2/F.d 1) (a^2) := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  letI := F.relations_prime
  rw [← (F.presentation full).trdeg_eq] at large
  rw [p,q]
  exact last_contact (Angle.of_real hs hu s1 u1 su) hs (Jet.normalized_le F p q) large nz good hit

/-- The reciprocal chart is regular at the excluded squared parameter
11. Its positive axial ratio cannot carry a positive squared parameter
at the remaining collision. -/
theorem reciprocal {a b : ℂ} (cyl : F.cyl 2 a b) (nb : b ≠ 0)
    (pole : (a/b)^2 = 11) : False := by
  have na : a ≠ 0 := by intro ha; rw [ha] at pole; norm_num at pole
  have sq : (-b / -a)^2 = (11:ℂ)⁻¹ := by
    rw [neg_div_neg_eq,← inv_div,inv_pow,pole]
  have good : (-b / -a)^2 ≠ 11 := by rw [sq]; norm_num
  have hp := F.positive_change false pos
  have h := finite_hit (F.change false) (F.change_full false full) hp large
    (div_ne_zero (neg_ne_zero.mpr nb) (neg_ne_zero.mpr na)) good
    ((F.change false).chart_hit (F.exchange cyl) (neg_ne_zero.mpr na))
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := (F.change false).normalize hp
  rw [p,q,sq] at h
  have spec := Angle.of_real hs hu s1 u1 su
  have eq := (Third.plus_progression spec h.1 ((Third.plus_iff spec).mpr h.2)).1
  have neg : (u:ℂ) = -11 := by linear_combination 11*eq
  have : u = -11 := by exact_mod_cast neg
  linarith

theorem line_hit {a b : ℂ} (cyl : F.cyl 2 a b) : direction a b ∈ lineSet F.d := by
  rw [lineSet,direction]
  split
  · exact infinity _ _
  rename_i nb
  rw [membership]
  by_cases nz : a/b = 0
  · exact Or.inl nz
  have good : (a/b)^2 ≠ 11 := fun e => reciprocal F full pos large cyl nb e
  exact Or.inr (finite_hit F full pos large nz good (F.chart_hit cyl nb))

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
end Ericksen.AppendixJ.Exact
