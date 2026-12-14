import CylinderSurface
import PaperFinite
import AppendixJ.ThirdFrame
import AppendixJ.BalanceMinors

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Every cylinder incidence on a hypothetical oversized component
of the paper ideal can be expressed at an endpoint or a listed root.
This restriction is independent of how the incidence is obtained. -/
theorem paper_frame_contact {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) {m : Fin 3} {a b : ℂ}
    (nz : a ≠ 0 ∨ b ≠ 0) (cyl : (orderedFrame pos lo hi q large).cyl m a b) :
    ∃ (G : LabelFrame (P ⧸ I)) (t : ℂ), (orderedFrame pos lo hi q large).charts G ∧
      t^2 ≠ 11 ∧ cylinderPoint t ∈ zeroLocus G.relations ∧
      (t = 0 ∨ t^2 ∈ Third.candidates (G.d 0 / G.d 1) (G.d 2 / G.d 1)) := by
  letI := q.1.1
  apply Third.frame_contact _ (ordered_frame_full pos lo hi q large) _ large nz cyl
  obtain ⟨hs,hu,_⟩ := ordered_ruler pos lo hi
  intro i
  fin_cases i
  · exact ⟨d 0 / d 1,by linarith,rfl⟩
  · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
  · exact ⟨d 2 / d 1,hu,rfl⟩

theorem paper_third_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Third.AllChecks) :
    DimensionBound d :=
  paper_finite_dimension pos lo hi det (Third.finite data)

theorem ordered_dimension_from_third
    (polys : Balance.Determinants)
    (entries : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Balance.Comparisons s u)
    (data : Third.AllChecks) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  ordered_dimension_from_finite (fun s u hs lo hi =>
    Balance.identities hs lo hi polys (entries s u hs lo hi)) (Third.finite data)

/-- A single spectrum-dependent exceptional set controls all components
through each point. The two inequalities are for the ambient local
ring of the paper ideal, including points on several components. -/
theorem paper_cylinder_dimensions {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0) (m : Fin 3) :
    let S := Third.axisSet ![((d 0 / d 1 : ℝ) : ℂ),1,((d 2 / d 1 : ℝ) : ℂ)] m
    S.card ≤ 38 ∧ ∀ a b : ℂ, Third.mixing m a b ∉ S →
      let n := pointDimension (paperIdeal d) (cylinderState m a b)
        (complex_cylinder_in_cone d (ordered_simple pos lo hi) m a b)
      2 ≤ n ∧ n ≤ 3 := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  refine ⟨Third.count_axes hs hu lt m,?_⟩
  intro a b off
  refine ⟨cylinder_point_dimension_lower d (ordered_simple pos lo hi) m a b,?_⟩
  apply (point_bound_iff_components _ _ _ 3).mpr
  intro I q hit
  haveI := q.1.1
  have small := Third.through_point (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q Third.one_chart hit off
  apply dimension_of_component_trdeg (K := ℂ) I 3
  intro J h
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at h
  subst J
  exact small

/-- The exceptional parameters live on the projective mixing line.
This is the local upper bound of J.S3 for the ordered paper ideal. -/
theorem paper_finite_exceptional_set {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0) (m : Fin 3) :
    ∃ S : Finset (Option ℂ), S.card ≤ 38 ∧ ∀ a b : ℂ, Third.mixing m a b ∉ S →
      pointDimension (paperIdeal d) (cylinderState m a b)
        (complex_cylinder_in_cone d (ordered_simple pos lo hi) m a b) ≤ 3 := by
  obtain ⟨size,bounds⟩ := paper_cylinder_dimensions pos lo hi m
  exact ⟨_,size,fun a b h => (bounds a b h).2⟩

/-- Use the two planar orders before passing to the local tests.
The ordinary relative input is now restricted to sixteen possible
squared values at each normalized spectrum. -/
theorem paper_framed_dimension {d : Vec 3} (pos : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0)
    (det : Jet.identities (d 2 / d 1) (d 0 / d 1)) (data : Third.FrameChecks) :
    DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := incidence_of_identities pos lo hi q large det
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  apply Third.cylinder_bound _ (ordered_frame_full pos lo hi q large) _ data nz cyl
  intro i
  fin_cases i
  · exact ⟨d 0 / d 1,zero_lt_one.trans hs,rfl⟩
  · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
  · exact ⟨d 2 / d 1,hu,rfl⟩

theorem ordered_dimension_from_frame_checks
    (polys : Balance.Determinants)
    (entries : ∀ s u : ℝ, 0 < s → s < 1 → 1 < u → Balance.Comparisons s u)
    (data : Third.FrameChecks) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d := by
  intro d pos lo hi _
  obtain ⟨a,b,c⟩ := ordered_ruler pos lo hi
  exact paper_framed_dimension pos lo hi (Balance.identities b c a polys (entries _ _ b c a)) data

end Ericksen.AppendixJ.Integration
