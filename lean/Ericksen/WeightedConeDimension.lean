import Ericksen.SweptPhysicalSurface

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility MvPolynomial
open scoped ContDiff

/-- Every state whose entire complex weighted line is compatible belongs
to the paper's ordinary compatibility zero set, by evaluation at scale one. -/
theorem compatible_state_cone_subset (d : V) : compatibleStateCone d⊆zeroLocus (paperIdeal d) := by
  intro x hx; simpa only [one_pow,one_mul] using hx 1

/-- Positive dilation of any real point of the compatible complex cone
stays inside it. The identity also holds for every real scale. -/
theorem real_dilation_in_state_cone {d : V} {S : Vec 17} (inside : (fun i => (S i : ℂ))∈compatibleStateCone d)
    (a : ℝ) : (fun i => (dilation a S i : ℂ))∈compatibleStateCone d := by
  intro b
  simpa [dilation,mul_pow,mul_assoc] using inside (b*(a:ℂ))

/-- The physical rank-two germ forces complex dimension at least three
after allowing the missing scale. This lower bound requires no dimension
certificate and applies to the actual vanishing ideal of the compatible cone. -/
theorem physical_cone_dimension_lower {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) :
    3≤Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (compatibleStateCone d)) ∧
    3≤ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (compatibleStateCone d)) := by
  obtain ⟨j,nz⟩ := twisting_projective_pivot pos inj h
  obtain ⟨a,σ,t,_,ma,_,ss,gs,_,_,mono⟩ := physical_scaled_surface_chart f pos inj h nz
  let G := fun v => dilation (Real.exp (t v)) (projectiveSlice j (chartMeridianState f (σ v)))
  let J := vanishingIdeal (compatibleStateCone d)
  have lim : Tendsto σ (𝓝 a) (𝓝 f.point) := ma ▸ ss.continuousAt.tendsto
  have van : ∀ᶠ z in 𝓝 a,∀ Q∈J,eval (fun i => (G z i : ℂ)) Q=0 :=
    (lim.eventually (physical_signed_section_germ f pos inj nz)).mono fun z hz Q hQ =>
      hQ _ (real_dilation_in_state_cone hz.1 (Real.exp (t z)))
  have td := RealRank.dimension_of_injective_derivative J G a _ (gs.hasStrictFDerivAt (by simp)) mono van
  refine ⟨by simpa using td,?_⟩
  by_contra! small
  have cap := affine_ring_trdeg_bound (MvPolynomial (Fin 17) ℂ ⧸ J) 2 (WithBot.lt_add_one_iff (m:=2) |>.mp (by simpa using small))
  exact (by norm_num : ¬(3:Cardinal.{0})≤2) (td.trans cap)

/-- At such a physical mark the actual Appendix G compatibility ring has
transcendence degree and Krull dimension at least three. -/
theorem physical_paper_dimension_lower {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) :
    3≤Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) ∧
    3≤ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) := by
  have le : paperIdeal d≤vanishingIdeal (compatibleStateCone d) :=
    fun Q hQ x hx => compatible_state_cone_subset d hx Q hQ
  let g : (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) →ₐ[ℂ] _ := ⟨Ideal.Quotient.factor le,fun _ => rfl⟩
  obtain ⟨td,dim⟩ := physical_cone_dimension_lower f pos inj h
  exact ⟨td.trans (trdeg_le_of_surjective g (Ideal.Quotient.factor_surjective le)),
    dim.trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective le))⟩

/-- The fixed-spectrum upper bound is sharp at a hypothetical twisting
pure pair: both dimensions of the Appendix G compatibility ring equal
three, and both dimensions of the closure of the signed local image equal two. -/
theorem twisting_cone_and_surface_dimensions {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) (bound : DimensionBound d) :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d)=3 ∧
    ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d)=3 ∧
    ∃ j : Fin 17,f.state j≠0 ∧
      let F := fun z i => (projectiveSlice j (chartMeridianState f z) i : ℂ)
      ∃ U : Set V,IsOpen U ∧ f.point∈U ∧ ∀ N∈𝓝 f.point,N⊆U →
        ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (F '' N))=2 ∧
        Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (F '' N))=2 := by
  obtain ⟨lo,dim⟩ := physical_paper_dimension_lower f pos inj h
  obtain ⟨j,nz⟩ := twisting_projective_pivot pos inj h
  refine ⟨le_antisymm bound lo,le_antisymm ?_ dim,j,nz,twisting_surface_on_every_neighborhood f pos inj h bound nz⟩
  apply dimension_of_component_trdeg (K:=ℂ) (paperIdeal d) 3
  intro I m
  let g : (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) →ₐ[ℂ] _ := ⟨Ideal.Quotient.factor m.1.2,fun _ => rfl⟩
  exact (trdeg_le_of_surjective g (Ideal.Quotient.factor_surjective m.1.2)).trans bound

end
end Ericksen.Plane
