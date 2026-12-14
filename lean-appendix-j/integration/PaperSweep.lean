import PaperThird
import AppendixJ.SweepFixed

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- On the original paper ideal the local bounds are simultaneous
over all components. The six candidates include the two endpoints.
The relative section is used here as well as fixed-angle separation. -/
theorem paper_six_directions {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0) (m : Fin 3) :
    let S := Sweep.axisSet ![((d 0 / d 1 : ℝ) : ℂ),1,((d 2 / d 1 : ℝ) : ℂ)] m
    S.card = 6 ∧ ∀ a b : ℂ, Third.mixing m a b ∉ S →
      let n := pointDimension (paperIdeal d) (cylinderState m a b)
        (complex_cylinder_in_cone d (ordered_simple pos lo hi) m a b)
      2 ≤ n ∧ n ≤ 3 := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  refine ⟨Sweep.axis_size hs hu lt m,?_⟩
  intro a b off
  refine ⟨cylinder_point_dimension_lower d (ordered_simple pos lo hi) m a b,?_⟩
  apply (point_bound_iff_components _ _ _ 3).mpr
  intro I q hit
  haveI := q.1.1
  have small := Sweep.through_point (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q hit off
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro J h
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at h
  subst J
  exact small

variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    (test : Sweep.OffAt (d 2 / d 1) (d 0 / d 1))
    (entries : Sweep.OneCenter (d 2 / d 1) (d 0 / d 1))

include pos lo hi test entries

theorem incidence_from_one_center {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x ((circuitColumns d).map (eval x)) := by
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  obtain ⟨T⟩ := Sweep.witness b c a _ (ascending_frame pos lo hi q large) test entries
  exact paper_row_incidence pos lo hi (paper_coverage pos lo hi) q large T

omit test in
theorem progression_incidence (on : (d 2 / d 1)*(d 0 / d 1) = 1)
    {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x ((circuitColumns d).map (eval x)) :=
  incidence_from_one_center pos lo hi (fun h => (h on).elim) entries q large

/-- Specialize the seven remaining relative sections and the two
collision tests only after obtaining incidence. -/
theorem paper_sweep_dimension (data : Sweep.Tests) : DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := incidence_from_one_center pos lo hi test entries q large
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  apply Jet.cylinder_bound _ (ordered_frame_full pos lo hi q large) _ (Sweep.finite data) nz cyl
  intro i
  fin_cases i
  · exact ⟨d 0 / d 1,zero_lt_one.trans hs,rfl⟩
  · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
  · exact ⟨d 2 / d 1,hu,rfl⟩

theorem paper_fixed_spectrum (data : Sweep.Required (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := incidence_from_one_center pos lo hi test entries q large
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  exact Sweep.one_spectrum _ (ordered_frame_full pos lo hi q large) rfl hs hu lt data nz cyl

/-- For a nonprogression, the collision, pole, and negative collision
tests do not occur for any axis. -/
theorem paper_off_progression
    (off : (d 2 / d 1)*(d 0 / d 1) ≠ 1)
    (data : Sweep.sixOrders Sweep.Generic (d 0 / d 1) (d 2 / d 1)) : DimensionBound d :=
  paper_fixed_spectrum pos lo hi test entries ((Sweep.off_required off).mpr data)

omit test in
/-- On a geometric progression only the two middle-axis orders require
collision calculations. The determinant for this spectrum is internal. -/
theorem paper_on_progression
    (on : (d 2 / d 1)*(d 0 / d 1) = 1)
    (outer : Sweep.Extreme (d 0 / d 1) (d 2 / d 1))
    (middle : Sweep.Special ((d 2 / d 1)/(d 0 / d 1)) (1/(d 0 / d 1)) ∧
      Sweep.Special ((d 0 / d 1)/(d 2 / d 1)) (1/(d 2 / d 1))) :
    DimensionBound d :=
  paper_fixed_spectrum pos lo hi (fun h => (h on).elim) entries
    ((Sweep.on_required on).mpr ⟨outer,middle⟩)

omit pos lo hi test entries in
theorem ordered_dimension_from_sweep
    (off : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Sweep.OffAt s u)
    (centers : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Sweep.OneCenter s u)
    (data : Sweep.Tests) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e := by
  intro e p l h _
  obtain ⟨a,b,c⟩ := ordered_ruler p l h
  exact paper_sweep_dimension p l h (off _ _ b c a) (centers _ _ b c a) data

omit pos lo hi test entries in
theorem ordered_dimension_from_sweep_formula
    (off : Sweep.OffFormula)
    (comparisons : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Balance.Comparisons s u)
    (data : Sweep.Tests) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  ordered_dimension_from_sweep (fun _ _ hp l h => Sweep.off_of_formula hp l h off)
    (fun s u hp l h => Sweep.one_center h (comparisons s u hp l h)) data

end Ericksen.AppendixJ.Integration
