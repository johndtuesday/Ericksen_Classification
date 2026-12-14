import AppendixJ.SpatialGenerators

namespace Ericksen.AppendixJ
open Module LinearMap Submodule

variable (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ)

/-- Spatial motion modulo the Euler line at a representative of the ray. -/
noncomputable def spatialProjection :=
  (span ℂ {jetEuler x}).mkQ.comp F.mulVecLin

theorem projected_kernel (v : Fin 3 → ℂ) :
    v ∈ ker (spatialProjection x F) ↔ F.mulVecLin v ∈ span ℂ {jetEuler x} :=
  Submodule.Quotient.mk_eq_zero _

theorem killing_in_projected : ker F.mulVecLin ≤ ker (spatialProjection x F) :=
  ker_le_ker_comp _ _

/-- The map from the plane of coefficients with zero projected motion
to the Euler line at the chosen representative. -/
noncomputable def fiberDilation :
    ker (spatialProjection x F) →ₗ[ℂ] span ℂ {jetEuler x} :=
  codRestrict _ (F.mulVecLin.domRestrict _) (fun v => (projected_kernel x F _).mp v.property)

theorem dilation_onto (lift : jetEuler x ∈ range F.mulVecLin) :
    Function.Surjective (fiberDilation x F) := by
  obtain ⟨w,hw⟩ := lift
  rintro ⟨y,hy⟩
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
  have he : F.mulVecLin (a • w) = a • jetEuler x := by rw [map_smul,hw]
  refine ⟨⟨a • w,(projected_kernel x F _).mpr (he.symm ▸ hy)⟩,Subtype.ext ?_⟩
  exact he

/-- Exactness in the middle of the second sequence. -/
theorem dilation_kernel :
    ker (fiberDilation x F) = range (inclusion (killing_in_projected x F)) := by
  ext v
  constructor
  · intro h
    exact ⟨⟨v.val,show F.mulVecLin v.val = 0 from congrArg Subtype.val (mem_ker.mp h)⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact mem_ker.mpr (Subtype.ext (mem_ker.mp u.property))

/-- The two short exact sequences at a point. The first projection
takes values in its image. This does not assert bundle descent. -/
theorem moving_fiber_sequences (lift : jetEuler x ∈ range F.mulVecLin) :
    Function.Injective (ker (spatialProjection x F)).subtype ∧
    range (ker (spatialProjection x F)).subtype = ker (spatialProjection x F).rangeRestrict ∧
    Function.Surjective (spatialProjection x F).rangeRestrict ∧
    Function.Injective (inclusion (killing_in_projected x F)) ∧
    range (inclusion (killing_in_projected x F)) = ker (fiberDilation x F) ∧
    Function.Surjective (fiberDilation x F) := by
  refine ⟨Subtype.val_injective,?_,surjective_rangeRestrict _,inclusion_injective _,
    (dilation_kernel x F).symm,dilation_onto x F lift⟩
  rw [range_subtype,ker_rangeRestrict]

theorem projected_rank (nx : x ≠ 0) (lift : jetEuler x ∈ range F.mulVecLin) :
    finrank ℂ (range (spatialProjection x F)) + 1 = F.rank := by
  have f := F.mulVecLin.finrank_range_add_finrank_ker
  change F.rank + _ = _ at f
  have p := (spatialProjection x F).finrank_range_add_finrank_ker
  have d := (fiberDilation x F).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (dilation_onto x F lift),finrank_top,
    finrank_span_singleton (jet_euler_nonzero nx),dilation_kernel,
    LinearMap.finrank_range_of_inj (inclusion_injective _)] at d
  omega

theorem moving_fiber_dimensions (nx : x ≠ 0) (lift : jetEuler x ∈ range F.mulVecLin)
    (rank : F.rank = 2) :
    finrank ℂ (range (spatialProjection x F)) = 1 ∧
    finrank ℂ (ker (spatialProjection x F)) = 2 ∧ finrank ℂ (ker F.mulVecLin) = 1 := by
  have r := projected_rank x F nx lift
  have d := (spatialProjection x F).finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_fin] at d
  exact ⟨by omega,by omega,rank_two_kernel_line F rank⟩

end Ericksen.AppendixJ
