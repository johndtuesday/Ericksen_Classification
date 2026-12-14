import AppendixJ.TwistDenominator

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1600000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  (G : GenericSlice K Z) (L : TwistSystem K) (r s : ℕ)

/-- Each generator of the denominator ideal lifts in every degree,
with the same shift even for a lift that lowers degree. -/
theorem twist_product {d : P} (hd : d ∈ twistDenominators G L r s)
    (p : P) (n : ℕ) :
    G.φ (weightedHomogeneousComponent cylinderWeight (n+r) (p*d)) ∈
      L.lifts (gradeImage G (n+s)) := by
  obtain ⟨k,hk,u,hu,eq⟩ := hd
  have decomp := sum_weightedHomogeneousComponent cylinderWeight p
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p)] at decomp
  rw [← decomp,Finset.sum_mul,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  have hh := weightedHomogeneousComponent_isWeightedHomogeneous (w := cylinderWeight) i p
  by_cases e : n+r = i+(k+r)
  · rw [e,(hh.mul hk).weightedHomogeneousComponent_same,map_mul]
    refine ⟨_,?_,L.scale (G.φ _) eq⟩
    intro j
    rw [Pi.smul_apply,smul_eq_mul,show n+s=i+(k+s) by omega]
    exact gradeImage_product G (gradeImage_mem G hh) (hu j)
  · rw [(hh.mul hk).weightedHomogeneousComponent_ne _ e,map_zero]
    exact Submodule.zero_mem _

theorem twist_ideal {d : P} (hd : d ∈ Ideal.span (twistDenominators G L r s))
    (p : P) (n : ℕ) :
    G.φ (weightedHomogeneousComponent cylinderWeight (n+r) (p*d)) ∈
      L.lifts (gradeImage G (n+s)) := by
  induction hd using Submodule.span_induction generalizing p with
  | mem d h => exact twist_product G L r s h p n
  | zero => simp
  | add d e _ _ hd he =>
    rw [mul_add,map_add,map_add]
    exact Submodule.add_mem _ (hd p) (he p)
  | smul a b _ ih =>
    rw [smul_eq_mul,← mul_assoc]
    exact ih _

theorem twist_powers (cover : CoversPuncture Z) (loc : LocalTwist G L r s) (i : Fin 17) :
    ∃ k : ℕ, X i ^ k ∈ Z ⊔ Ideal.span (twistDenominators G L r s) := by
  let I := Z ⊔ Ideal.span (twistDenominators G L r s)
  have hit : X i ∈ vanishingIdeal (zeroLocus I) := by
    intro x hx
    by_cases z : x = 0
    · simp [z]
    have hz := zeroLocus_anti_mono (show Z ≤ I from le_sup_left) hx
    obtain ⟨y,t,h⟩ := cover x hz z
    obtain ⟨d,hd,nd⟩ := twist_denominator_at G L r s loc h
    exact (nd (hx d (show d ∈ I from le_sup_right
      (b := Ideal.span (twistDenominators G L r s)) (Ideal.subset_span hd)))).elim
  rw [vanishingIdeal_zeroLocus_eq_radical] at hit
  exact hit

/-- Local solvability on the normalized charts implies actual lifts in
the evaluated homogeneous pieces, simultaneously for every high twist. -/
theorem twist_cutoff (cover : CoversPuncture Z) (loc : LocalTwist G L r s) :
    ∃ N : ℕ, ∀ n ≥ N, gradeImage G (n+r) ≤ L.lifts (gradeImage G (n+s)) := by
  choose k hk using twist_powers G L r s cover loc
  refine ⟨(∑ i, k i * cylinderWeight i)+1,?_⟩
  intro n hn z hz
  obtain ⟨p,hp,rfl⟩ := hz
  have hom : IsWeightedHomogeneous cylinderWeight p (n+r) := hp
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp
    (high_grade_in_ideal _ k hk (by omega) hom)
  have h := twist_ideal G L r s hb 1 n
  rw [one_mul] at h
  have t := congrArg (fun f => G.φ (weightedHomogeneousComponent cylinderWeight (n+r) f)) eq
  have zero : G.φ (weightedHomogeneousComponent cylinderWeight (n+r) a) = 0 :=
    G.point.hit (G.gradedCone a ha _)
  simp only [map_add,zero,zero_add,hom.weightedHomogeneousComponent_same] at t
  change G.φ p ∈ _
  rwa [← t]

end Ericksen.AppendixJ
