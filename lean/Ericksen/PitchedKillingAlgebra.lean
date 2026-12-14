import Ericksen.StationaryScrewWords
import Ericksen.ProperRotationRank

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- The squared adjoint plus angular speed squared. When the second spin is perpendicular to the first, its spin component cancels. -/
def screwTranslationCandidate (p q : KillingData) : KillingData :=
  p.commutator (p.commutator q)+(dotProduct p.1 p.1) • q

/-- Exact angular component of the squared-adjoint combination. -/
theorem screw_candidate_spin (p q : KillingData) :
    (screwTranslationCandidate p q).1=dotProduct p.1 q.1 • p.1 := by
  funext i; fin_cases i <;> simp [screwTranslationCandidate,KillingData.commutator,crossProduct,dotProduct,Fin.sum_univ_three] <;> ring

/-- Projection of its translation onto the second spin. For transverse spins the first term is zero and a nonzero pitch survives. -/
theorem screw_candidate_projection (p q : KillingData) :
    dotProduct q.1 (screwTranslationCandidate p q).2=
      dotProduct p.1 q.1*(dotProduct p.1 q.2+2*dotProduct p.2 q.1)
        -2*dotProduct q.1 q.1*dotProduct p.1 p.2 := by
  simp [screwTranslationCandidate,KillingData.commutator,crossProduct,dotProduct,Fin.sum_univ_three]; ring

/-- The construction stays in the Lie algebra of matched Killing pairs, with coefficients chosen in the source ruler and carried to the target. -/
theorem matched_screw_candidate {c : Chart} {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace c) (hq : q∈matchedKillingSpace c) :
    ∃ v∈matchedKillingSpace c,v.1=screwTranslationCandidate p.1 q.1 := by
  let K : KillingData × KillingData := (p.1.commutator q.1,p.2.commutator q.2)
  have hK : K∈matchedKillingSpace c := matched_killing_commutator c hp hq
  exact ⟨_,(matchedKillingSpace c).add_mem (matched_killing_commutator c hp hK)
    ((matchedKillingSpace c).smul_mem (dotProduct p.1.1 p.1.1) hq),rfl⟩

/-- Two independent source Killing data, one genuinely pitched, produce a matched nonzero material translation. This is a Lie-algebra statement on the original chart. -/
theorem matched_translation_from_pitched_pair {c : Chart} {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace c) (hq : q∈matchedKillingSpace c)
    (pitch : dotProduct p.1.1 p.1.2≠0) (indep : ∀ a : ℝ,q.1≠a • p.1) :
    ∃ v∈matchedKillingSpace c,v.1.1=0 ∧ v.1.2≠0 := by
  by_cases par : ∃ a : ℝ,q.1.1=a • p.1.1
  · obtain ⟨a,e⟩ := par
    let v := q-a • p
    have z : v.1.1=0 := sub_eq_zero.mpr e
    refine ⟨v,(matchedKillingSpace c).sub_mem hq ((matchedKillingSpace c).smul_mem a hp),z,?_⟩
    intro h
    exact indep a (sub_eq_zero.mp (show q.1-a • p.1=0 from Prod.ext z h))
  · let K : KillingData × KillingData := (p.1.commutator q.1,p.2.commutator q.2)
    have nz : p.1.1≠0 := by intro h; simpa [h] using pitch
    have nk : K.1.1≠0 := by
      have li := (LinearIndependent.pair_iff' nz).mpr (fun a e=>par ⟨a,e.symm⟩)
      have ne := crossProduct_ne_zero_iff_linearIndependent.mpr li
      change crossProduct q.1.1 p.1.1≠0
      intro h; apply ne; rw [←cross_anticomm q.1.1 p.1.1,h,neg_zero]
    have perp : dotProduct p.1.1 K.1.1=0 := dot_cross_self _ _
    obtain ⟨v,hv,source⟩ := matched_screw_candidate hp (show K∈matchedKillingSpace c from matched_killing_commutator c hp hq)
    refine ⟨v,hv,?_,?_⟩
    · rw [source,screw_candidate_spin,perp,zero_smul]
    · intro h
      have e := screw_candidate_projection p.1 K.1
      rw [←source,h,dotProduct_zero,perp,zero_mul,zero_sub] at e
      exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (fun h=>nk (dotProduct_self_eq_zero.mp h))) pitch) (neg_eq_zero.mp e.symm)
end
end Ericksen.Plane.CylinderModes
