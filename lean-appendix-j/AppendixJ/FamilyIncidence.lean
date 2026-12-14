import AppendixJ.MinimalRay

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1500000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} [I.IsPrime] [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (M : ComponentFields I B) (L : PolynomialFamily Z B) (sub : I ≤ Z)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
    (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (tests : CenterPivot I s u)
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
include spec M L sub co stable tests hx nx

/-- The incidence step on a selected prime family. Every nonvertex
point is cylindrical, with the spatial rates fixed. -/
theorem PolynomialFamily.cylinder_incidence (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    CylinderReading x (B.map (eval x)) := by
  exact L.cylinder_at spec sub M co hx nx
    (oversized_spatial_rank_pos spec I stable large tests (zeroLocus_anti_mono sub hx) nx (co x hx nx))

theorem PolynomialFamily.chart_incidence (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ m, (∃ t, cylinderState m t 1 ∈ zeroLocus I) ∨ cylinderState m 1 0 ∈ zeroLocus I := by
  obtain ⟨m,a,b,nz,eq,_⟩ := L.cylinder_incidence spec M sub co stable tests hx nx large
  have reduce (k : ℂˣ) (y) (e : cylinderState m a b = scale cylinderWeight k y) :
      y ∈ zeroLocus I := by
    have h := stable k⁻¹ x (zeroLocus_anti_mono sub hx)
    rwa [eq,e,scale_mul,inv_mul_cancel,scale_one] at h
  refine ⟨m,?_⟩
  rcases cylinder_chart_cover m a b nz with ⟨k,t,ht⟩|⟨k,hk⟩
  · exact Or.inl ⟨t,reduce k _ ht⟩
  · exact Or.inr (reduce k _ hk)

/-- Expose the two remaining local obligations on each axial label. -/
theorem PolynomialFamily.dimension_from_charts
    (finite : ∀ m t, cylinderState m t 1 ∈ zeroLocus I → Algebra.trdeg ℂ (P ⧸ I) ≤ 3)
    (infinity : ∀ m, cylinderState m 1 0 ∈ zeroLocus I → Algebra.trdeg ℂ (P ⧸ I) ≤ 3) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  obtain ⟨m,h⟩ := L.chart_incidence spec M sub co stable tests hx nx large
  rcases h with ⟨t,h⟩|h
  · exact (not_le_of_gt large) (finite m t h)
  · exact (not_le_of_gt large) (infinity m h)

end Ericksen.AppendixJ
