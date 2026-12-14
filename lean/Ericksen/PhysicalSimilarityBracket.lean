import Ericksen.SimilarityCommutator

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix

/-- The affine mixed bracket pair belongs to the actual local matched
Killing space. The symmetric Hessian terms cancel under differentiation
of the two physical matching laws. -/
theorem matched_similarity_bracket (c : Chart) {a b : ℝ} (D : Generator a) (E : Generator b)
    (s t : Generator 0)
    (sim : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (D.field z)=E.field (placed c z))
    (rot : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (s.field z)=t.field (placed c z)) :
    (similarityKillingBracket D s,similarityKillingBracket E t)∈matchedKillingSpace c := by
  change ∀ᶠ z in 𝓝 c.base.coords,_
  filter_upwards [c.openSource.mem_nhds c.hasBase,eventually_eventually_nhds.mpr sim,eventually_eventually_nhds.mpr rot] with z hz hd hs
  have sm : ContDiffAt ℝ 2 (placed c) z := (c.smooth.contDiffAt (c.openSource.mem_nhds hz)).of_le (by decide)
  rw [similarity_killing_bracket_field,similarity_killing_bracket_field]
  exact (bracket_of_related_fields _ _ _ _ _ z sm (similarity_field_derivative D _).differentiableAt
    (similarity_field_derivative s _).differentiableAt (similarity_field_derivative E _).differentiableAt
    (similarity_field_derivative t _).differentiableAt hd hs).symm

/-- Rank one of the actual matched Killing space forces the mixed
bracket to vanish in both configurations. Only the source rotation
needs a nonzero spin for this conclusion. -/
theorem rank_one_matched_similarity_commutes (c : Chart) {a b : ℝ} (D : Generator a) (E : Generator b)
    (s t : Generator 0) (spin : s.spin≠0) (dim : Module.finrank ℝ (matchedKillingSpace c)=1)
    (sim : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (D.field z)=E.field (placed c z))
    (rot : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (s.field z)=t.field (placed c z)) :
    similarityKillingBracket D s=0 ∧ similarityKillingBracket E t=0 := by
  let R : matchedKillingSpace c := ⟨(s.data,t.data),by
    change ∀ᶠ z in 𝓝 c.base.coords,_
    simpa only [Generator.data_field] using rot⟩
  let B : matchedKillingSpace c := ⟨_,matched_similarity_bracket c D E s t sim rot⟩
  have nz : R≠0 := fun eq => spin (congrArg (fun q : matchedKillingSpace c => q.val.1.1) eq)
  obtain ⟨μ,h⟩ := (finrank_eq_one_iff_of_nonzero' R nz).mp dim B
  have src : similarityKillingBracket D s=μ • s.data := congrArg (fun v : matchedKillingSpace c => v.val.1) h.symm
  have tgt : similarityKillingBracket E t=μ • t.data := congrArg (fun v : matchedKillingSpace c => v.val.2) h.symm
  obtain ⟨zero,br⟩ := mixed_bracket_scalar_zero D s spin src
  exact ⟨br,by simpa only [zero,zero_smul] using tgt⟩

end
end Ericksen.Plane
