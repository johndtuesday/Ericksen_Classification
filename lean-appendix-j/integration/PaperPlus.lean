import PaperRadix
import AppendixJ.PlusLines
import AppendixJ.PlusFixed

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The middle axis contributes the two additional points exactly
when the ordered spectrum forms a geometric progression. -/
def reducedSamples (d : Vec 3) : Finset (Fin 17 → ℂ) :=
  Plus.samples ![((d 0 / d 1 : ℝ) : ℂ),1,((d 2 / d 1 : ℝ) : ℂ)]

variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
include pos lo hi

theorem reduced_count : (reducedSamples d).card =
    if (d 2 / d 1)*(d 0 / d 1) = 1 then 14 else 12 := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact Plus.exact_count a b c

/-- Each point is a genuine cylinder reading in the paper cone.
The bracket coordinates distinguish the representatives. -/
theorem reduced_cylinder {x} (mem : x ∈ reducedSamples d) :
    x ∈ zeroLocus (paperIdeal d) ∧ x ≠ 0 := by
  obtain ⟨⟨m,t⟩,_,rfl⟩ := Finset.mem_map.mp mem
  let p := Radix.pair m t
  change cylinderState m p.1 p.2 ∈ zeroLocus (paperIdeal d) ∧ cylinderState m p.1 p.2 ≠ 0
  refine ⟨complex_cylinder_in_cone d (ordered_simple pos lo hi) _ _ _,?_⟩
  intro z
  obtain ⟨a,b⟩ := cylinder_parameters m p.1 p.2
  rw [z] at a b
  exact (Radix.pair_nz m t).elim (· a.symm) (· b.symm)

theorem reduced_incidence {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ reducedSamples d, x ∈ zeroLocus I := by
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨p,r,t⟩ := ordered_ruler pos lo hi
  exact Plus.reduce_hit (circuit_data d (paper_coverage pos lo hi)) p r t
    (paper_coframe (ordered_simple pos lo hi)) q large nz hx

theorem reduced_incidence_krull {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < ringKrullDim (P ⧸ I)) : ∃ x ∈ reducedSamples d, x ∈ zeroLocus I := by
  apply reduced_incidence pos lo hi q
  by_contra! small
  apply (not_le_of_gt large)
  haveI := q.1.1
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro J h
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at h
  subst J
  exact small

/-- For each positive simple ordered spectrum, this equivalence
uses no local section, rank, or collision certificate. -/
theorem dimension_iff_reduced :
    DimensionBound d ↔ ∀ x ∈ reducedSamples d, ∀ hx : x ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) x hx ≤ 3 := by
  have e := dimension_iff_test_on_incidence (d := d) (reducedSamples d : Set (Fin 17 → ℂ))
    (fun _ q large => reduced_incidence_krull pos lo hi q large)
  refine ⟨fun small => e.mp ?_,fun p => affine_ring_trdeg_bound _ 3 (e.mpr p)⟩
  apply dimension_of_component_trdeg (K := ℂ) _ 3
  intro I q
  let f : (P ⧸ paperIdeal d) →ₐ[ℂ] (P ⧸ I) :=
    ⟨Ideal.Quotient.factor q.1.2, fun _ => rfl⟩
  exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective q.1.2)).trans small

theorem reduced_at_spectrum (data : Plus.AtSpectrum (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  exact Plus.fixed_bound _ (ordered_frame_full pos lo hi q large) rfl hs hu lt data nz cyl

theorem reduced_off_progression
    (off : (d 2 / d 1)*(d 0 / d 1) ≠ 1)
    (data : Sweep.sixOrders Plus.OuterData (d 0 / d 1) (d 2 / d 1)) :
    DimensionBound d :=
  reduced_at_spectrum pos lo hi ((Plus.off_iff off).mpr data)

theorem reduced_on_progression
    (on : (d 2 / d 1)*(d 0 / d 1) = 1)
    (outer : Plus.OuterTests (d 0 / d 1) (d 2 / d 1))
    (middle : Plus.MiddleData ((d 2 / d 1)/(d 0 / d 1)) (1/(d 0 / d 1)) ∧
      Plus.MiddleData ((d 0 / d 1)/(d 2 / d 1)) (1/(d 2 / d 1))) :
    DimensionBound d :=
  reduced_at_spectrum pos lo hi ((Plus.on_iff on).mpr ⟨outer,middle⟩)

theorem reduced_dimension (data : Plus.Tasks) : DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  apply Jet.cylinder_bound _ (ordered_frame_full pos lo hi q large) _ (Plus.finite data) nz cyl
  intro i
  fin_cases i
  · exact ⟨d 0 / d 1,zero_lt_one.trans hs,rfl⟩
  · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
  · exact ⟨d 2 / d 1,hu,rfl⟩


omit pos lo hi in
theorem ordered_dimension_from_reduced (data : Plus.Tasks) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  fun _ p l h _ => reduced_dimension p l h data

end
end Ericksen.AppendixJ.Integration
