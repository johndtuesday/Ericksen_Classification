import AppendixJ.TwoChartTrace

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {t : Fin m → E}

variable [Algebra ℂ E]

/-- The m independent ratios in the chart with pivot p. -/
noncomputable def chartVars (t : I → E) (p : J) (i : I) : E :=
  chartRatio t p (p.succAbove i)

noncomputable def chartBase (t : I → E) (p : J) : Subalgebra ℂ E :=
  Algebra.adjoin ℂ (Set.range (chartVars t p))

theorem chartRatio_mem (ht : ∀ i, t i ≠ 0) (p j : J) :
    chartRatio t p j ∈ chartBase t p := by
  by_cases e : j = p
  · rw [e,chartRatio_self ht]; exact one_mem _
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
  exact Algebra.subset_adjoin (Set.mem_range_self i)

theorem chartVars_generate (ht : ∀ i, t i ≠ 0)
    (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤) (p : J) :
    IntermediateField.adjoin ℂ (Set.range (chartVars t p)) = ⊤ := by
  let T := IntermediateField.adjoin ℂ (Set.range (chartVars t p))
  have mem (j : J) : chartRatio t p j ∈ T := by
    by_cases e : j = p
    · rw [e,chartRatio_self ht]; exact one_mem _
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  apply top_unique
  rw [← gen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have h := T.div_mem (mem i.succ) (mem 0)
  rw [chartRatio,chartRatio,div_div_div_cancel_right₀ (torusCoordinate_nonzero ht p)] at h
  change t i / 1 ∈ T at h
  rwa [div_one] at h

theorem chartBase_fractions (ht : ∀ i, t i ≠ 0)
    (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤) (p : J) :
    IsFractionRing (chartBase t p) E := by
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin ℂ (Set.range (chartVars t p)) := by
    rw [chartVars_generate ht gen]; trivial
  obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩

theorem chartVars_independent (ht : AlgebraicIndependent ℂ t)
    (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤) (p : J) :
    AlgebraicIndependent ℂ (chartVars t p) := by
  letI : IsFractionRing (Algebra.adjoin ℂ (Set.range (chartVars t p))) E :=
    chartBase_fractions ht.ne_zero gen p
  letI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range (chartVars t p))) E :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstanceAs (Algebra.IsAlgebraic E E))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (chartVars t p) ht.cardinalMk_le_trdeg).1

theorem chartBase_closed (ht : AlgebraicIndependent ℂ t)
    (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤) (p : J) :
    IsIntegrallyClosed (chartBase t p) := by
  let e := (chartVars_independent ht gen p).aevalEquiv
  letI : UniqueFactorizationMonoid (chartBase t p) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end Ericksen.AppendixJ
