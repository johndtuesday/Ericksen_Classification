import PaperSweep
import AppendixJ.RadixMinors
import AppendixJ.RadixFinite

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The ideal keeps the original decreasing order. Only the
Heisenberg calculation uses the reversed, increasing order. -/
def cylinderSamples (d : Vec 3) : Finset (Fin 17 → ℂ) :=
  Radix.points ![((d 0 / d 1 : ℝ) : ℂ),1,((d 2 / d 1 : ℝ) : ℂ)]

variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
include pos lo hi

theorem sample_count : (cylinderSamples d).card = 18 := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact Radix.eighteen a b c

/-- Each point is a genuine cylinder reading in the paper cone.
The bracket coordinates distinguish the eighteen representatives. -/
theorem sample_cylinder {x} (mem : x ∈ cylinderSamples d) :
    x ∈ zeroLocus (paperIdeal d) ∧ x ≠ 0 := by
  obtain ⟨⟨m,t⟩,_,rfl⟩ := Finset.mem_map.mp mem
  let p := Radix.pair m t
  change cylinderState m p.1 p.2 ∈ zeroLocus (paperIdeal d) ∧ cylinderState m p.1 p.2 ≠ 0
  refine ⟨complex_cylinder_in_cone d (ordered_simple pos lo hi) _ _ _,?_⟩
  intro z
  obtain ⟨a,b⟩ := cylinder_parameters m p.1 p.2
  rw [z] at a b
  exact (Radix.pair_nz m t).elim (· a.symm) (· b.symm)

theorem paper_cylinder_incidence {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x ((circuitColumns d).map (eval x)) := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact incidence_of_identities pos lo hi q large (Radix.identities b c a)

theorem sample_incidence {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ cylinderSamples d, x ∈ zeroLocus I := by
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨p,r,t⟩ := ordered_ruler pos lo hi
  exact Radix.reduce_hit (circuit_data d (paper_coverage pos lo hi)) p r t
    (paper_coframe (ordered_simple pos lo hi)) q large nz hx

theorem sample_incidence_krull {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < ringKrullDim (P ⧸ I)) : ∃ x ∈ cylinderSamples d, x ∈ zeroLocus I := by
  apply sample_incidence pos lo hi q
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
theorem dimension_iff_eighteen :
    DimensionBound d ↔ ∀ x ∈ cylinderSamples d, ∀ hx : x ∈ zeroLocus (paperIdeal d),
      pointDimension (paperIdeal d) x hx ≤ 3 := by
  have e := dimension_iff_test_on_incidence (d := d) (cylinderSamples d : Set (Fin 17 → ℂ))
    (fun _ q large => sample_incidence_krull pos lo hi q large)
  refine ⟨fun small => e.mp ?_,fun p => affine_ring_trdeg_bound _ 3 (e.mpr p)⟩
  apply dimension_of_component_trdeg (K := ℂ) _ 3
  intro I q
  let f : (P ⧸ paperIdeal d) →ₐ[ℂ] (P ⧸ I) :=
    ⟨Ideal.Quotient.factor q.1.2, fun _ => rfl⟩
  exact (trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective q.1.2)).trans small

theorem dimension_at_spectrum (data : Sweep.Required (d 0 / d 1) (d 2 / d 1)) :
    DimensionBound d := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact paper_fixed_spectrum pos lo hi (Radix.ordinary_test b c a) (Radix.center b c a) data

theorem dimension_off_progression
    (off : (d 2 / d 1)*(d 0 / d 1) ≠ 1)
    (data : Sweep.sixOrders Sweep.Generic (d 0 / d 1) (d 2 / d 1)) :
    DimensionBound d :=
  dimension_at_spectrum pos lo hi ((Sweep.off_required off).mpr data)

theorem dimension_on_progression
    (on : (d 2 / d 1)*(d 0 / d 1) = 1)
    (outer : Sweep.Extreme (d 0 / d 1) (d 2 / d 1))
    (middle : Sweep.Special ((d 2 / d 1)/(d 0 / d 1)) (1/(d 0 / d 1)) ∧
      Sweep.Special ((d 0 / d 1)/(d 2 / d 1)) (1/(d 2 / d 1))) :
    DimensionBound d :=
  dimension_at_spectrum pos lo hi ((Sweep.on_required on).mpr ⟨outer,middle⟩)

omit pos lo hi in
theorem ordered_dimension_from_sections (data : Sweep.Tests) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  ordered_dimension_from_sweep_formula Radix.off
    (fun _ _ hp l h => Radix.comparisons hp l h) data

omit pos lo hi in
theorem ordered_dimension_from_powers (data : Radix.Tasks) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  ordered_dimension_from_sections (Radix.to_sweep data)

end
end Ericksen.AppendixJ.Integration
