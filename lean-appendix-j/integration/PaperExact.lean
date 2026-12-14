import PaperMinus
import AppendixJ.ExactLines

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ
/-- The middle axis contributes the two additional points exactly
when the ordered spectrum forms a geometric progression. -/
def sectionSamples (d : Vec 3) : Finset (Fin 17 → ℂ) :=
  Exact.samples ![((d 0 / d 1 : ℝ) : ℂ),1,((d 2 / d 1 : ℝ) : ℂ)]

variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
include pos lo hi

theorem section_sample_count : (sectionSamples d).card =
    if (d 2 / d 1)*(d 0 / d 1) = 1 then 8 else 6 := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact Exact.exact_count a b c

/-- Each point is a genuine cylinder reading in the paper cone.
The bracket coordinates distinguish the representatives. -/
theorem section_sample_cylinder {x} (mem : x ∈ sectionSamples d) :
    x ∈ zeroLocus (paperIdeal d) ∧ x ≠ 0 := by
  obtain ⟨⟨m,t⟩,_,rfl⟩ := Finset.mem_map.mp mem
  let p := Radix.pair m t
  change cylinderState m p.1 p.2 ∈ zeroLocus (paperIdeal d) ∧ cylinderState m p.1 p.2 ≠ 0
  refine ⟨complex_cylinder_in_cone d (ordered_simple pos lo hi) _ _ _,?_⟩
  intro z
  obtain ⟨a,b⟩ := cylinder_parameters m p.1 p.2
  rw [z] at a b
  exact (Radix.pair_nz m t).elim (· a.symm) (· b.symm)

theorem section_sample_incidence {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ sectionSamples d, x ∈ zeroLocus I := by
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨p,r,t⟩ := ordered_ruler pos lo hi
  exact Exact.reduce_hit (circuit_data d (paper_coverage pos lo hi)) p r t
    (paper_coframe (ordered_simple pos lo hi)) q large nz hx

theorem section_sample_incidence_krull {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < ringKrullDim (P ⧸ I)) : ∃ x ∈ sectionSamples d, x ∈ zeroLocus I := by
  apply section_sample_incidence pos lo hi q
  by_contra! small
  apply (not_le_of_gt large)
  haveI := q.1.1
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro J h
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at h
  subst J
  exact small

/-- For each positive simple ordered spectrum, this equivalence
requires no further section or collision hypotheses. -/
theorem dimension_iff_samples :
    DimensionBound d ↔ ∀ x ∈ sectionSamples d, ∀ hx : x ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) x hx ≤ 3 := by
  have e := dimension_iff_test_on_incidence (d := d) (sectionSamples d : Set (Fin 17 → ℂ))
    (fun _ q large => section_sample_incidence_krull pos lo hi q large)
  refine ⟨fun small => e.mp ?_,fun p => affine_ring_trdeg_bound _ 3 (e.mpr p)⟩
  apply dimension_of_component_trdeg (K := ℂ) _ 3
  intro I q
  let f : (P ⧸ paperIdeal d) →ₐ[ℂ] (P ⧸ I) :=
    ⟨Ideal.Quotient.factor q.1.2, fun _ => rfl⟩
  exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective q.1.2)).trans small

theorem section_bound_at_spectrum (data : Exact.AtSpectrum (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  exact coefficient_bound_at_spectrum pos lo hi (Exact.orders hs hu lt data)

theorem section_bound_off_progression
    (off : (d 2 / d 1)*(d 0 / d 1) ≠ 1)
    (data : Sweep.sixOrders Radix.Gap.Sections (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  exact section_bound_at_spectrum pos lo hi (Exact.away_orders hs hu lt off data)

theorem section_bound_on_progression
    (outer : Radix.Gap.Sections (d 0/d 1) (d 2/d 1) ∧ Radix.Gap.Sections (1/(d 0/d 1)) ((d 2/d 1)/(d 0/d 1)) ∧
      Radix.Gap.Sections (d 2/d 1) (d 0/d 1) ∧ Radix.Gap.Sections (1/(d 2/d 1)) ((d 0/d 1)/(d 2/d 1)))
    (middle : Exact.Middle ((d 2/d 1)/(d 0/d 1)) (1/(d 0/d 1)) ∧
      Exact.Middle ((d 0/d 1)/(d 2/d 1)) (1/(d 2/d 1))) : DimensionBound d := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  exact section_bound_at_spectrum pos lo hi (Exact.middle_orders hs hu lt outer middle)

theorem dimension_from_sections (data : Exact.Tasks) : DimensionBound d :=
  dimension_from_coefficients pos lo hi (Exact.reduce data)

omit pos lo hi in
theorem ordered_dimension_from_endpoint_sections (data : Exact.Tasks) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  ordered_dimension_from_coefficients (Exact.reduce data)

end
end Ericksen.AppendixJ.Integration
