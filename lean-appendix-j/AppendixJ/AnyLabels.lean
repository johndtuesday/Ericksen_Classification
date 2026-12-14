import AppendixJ.CenterLabels
import AppendixJ.ClaspFinish

namespace Ericksen.AppendixJ.Unordered
open MvPolynomial
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 0 < s) (hu : 0 < u)
    (sp : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
include H hs hu sp co

/-- Choose the family in the original component. Only its generating
frame is relabeled, and only for the local calculation. No comparison
between differential ideals in two coordinate systems is required. -/
theorem component_any_labels (q : I ∈ W.minimalPrimes) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  letI := q.1.1
  obtain ⟨Z,le,m⟩ := H.select q (lt_trans (by norm_num) large)
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q le m
  obtain ⟨x,hx,nx⟩ := m.meets
  let M := H.fields q
  have C := M.from_coframe q.1.1 (positive_puncture q.1.1 (lt_trans (by norm_num) large))
    (fun y hy => co y (zeroLocus_anti_mono q.1.2 hy)) sp
  let F := M.frame sp C
  have full : F.full := M.frame_full sp C
  apply not_le_of_gt large
  rcases L.alternatives sp le M (fun y hy => co y (zeroLocus_anti_mono (q.1.2.trans le) hy)) with h|h
  · obtain ⟨zero,v,w,k,null,eq⟩ := h x hx nx
    have rate (i) : (B.map (eval x)).col i = (0 : Fin 3 → ℂ) i • jetEuler x := by
      rw [zero,Pi.zero_apply,zero_smul]; rfl
    have orb := M.frame_orbit sp C L le hx rate
    have br : bracketHead x = (fun j => (k : ℂ) * centerHead v w j) := by
      rw [eq,← centerHead_eq]
      funext j
      simp only [bracketHead,scale,cylinderWeight,Fin.append_left,pow_one]
    rw [br] at orb
    change 1^2 + v^2 + w^2 = 0 ∧ (s : ℂ) * 1^2 + v^2 + (u : ℂ) * w^2 = 0 at null
    have center : CenterAt (P ⧸ I) s 1 u := by
      refine ⟨F,v,w,?_,full,?_,?_,k,orb⟩
      · rw [Complex.ofReal_one]; rfl
      · simpa using null.1
      · simpa using null.2
    exact center.bound hs one_pos hu (by exact_mod_cast sp.ab)
      (by exact_mod_cast sp.bc) (by exact_mod_cast sp.ca.symm)
  · obtain ⟨k,a,b,nz,eq,rates⟩ := (h x hx nx).2
    have orb := M.frame_orbit sp C L le hx rates
    have head : bracketHead x = cylinderBrackets k a b := by
      rw [eq]
      funext j
      simp only [bracketHead,cylinderState,Fin.append_left]
    rw [head] at orb
    have pos : F.positive := by
      intro i
      fin_cases i
      · exact ⟨s,hs,rfl⟩
      · exact ⟨1,one_pos,(Complex.ofReal_one).symm⟩
      · exact ⟨u,hu,rfl⟩
    exact Contact.frame_bound F full pos nz orb

/-- All three labels are free. The unit for the metric is the second
entry, which need not lie between the other two. -/
theorem dimension_any_labels : Algebra.trdeg ℂ (P ⧸ W) ≤ 3 :=
  trdeg_from_minimal W (fun _ => component_any_labels H hs hu sp co)

end
end Ericksen.AppendixJ.Unordered
