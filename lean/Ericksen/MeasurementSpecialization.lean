import Ericksen.WeightedVertexSection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility
variable {K A Q ι : Type} [Field K] [CommRing A] [CommRing Q] [Algebra K A] [Algebra K Q]

/-- If a quotient turns each measurement into a scalar, a finite module
spanning family over the measurement algebra descends to a finite scalar spanning family. -/
theorem finite_measurement_specialization (m : ι→A) (finiteMap : FiniteMeasurements (K:=K) m)
    (q : A →ₐ[K] Q) (onto : Function.Surjective q) (values : ∀ j,∃ c,q (m j)=algebraMap K Q c) :
    Module.Finite K Q := by
  classical
  let B:=Algebra.adjoin K (range m)
  letI : Module.Finite B A:=finiteMap
  obtain ⟨b,u,span⟩:=Module.Finite.exists_fin (R:=B) (M:=A)
  let N:=Submodule.span K (range (q ∘ u))
  have scalar : B≤(⊥ : Subalgebra K Q).comap q:=by
    apply Algebra.adjoin_le;rintro _ ⟨j,rfl⟩
    obtain ⟨c,h⟩:=values j
    exact Algebra.mem_bot.mpr ⟨c,h.symm⟩
  refine ⟨Finset.univ.image (q ∘ u),?_⟩
  rw [Finset.coe_image,Finset.coe_univ,image_univ]
  apply eq_top_iff.mpr
  intro y _;obtain ⟨x,rfl⟩:=onto y
  obtain ⟨c,h⟩:=(Submodule.mem_span_range_iff_exists_fun B).mp (show x∈Submodule.span B (range u) by rw [span];trivial)
  rw [←h,map_sum]
  apply N.sum_mem;intro i _
  obtain ⟨k,hk⟩:=Algebra.mem_bot.mp (scalar (c i).property)
  change algebraMap K Q k=q (c i : A) at hk
  change q ((c i : A)*u i)∈N
  rw [map_mul,←hk,←Algebra.smul_def]
  exact N.smul_mem _ (Submodule.subset_span (mem_range_self i))

end
end Ericksen.Plane
