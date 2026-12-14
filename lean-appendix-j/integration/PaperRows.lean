import PaperSeeds
import AppendixJ.ConeFromCoframe
import Ericksen.FrameRank

namespace Ericksen.AppendixJ.Integration
open Frame Compatibility MvPolynomial Local
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    (pivot : PaperPivot d)

theorem ordered_simple (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) :
    Spectrum d :=
  ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr hi.ne',
    sub_ne_zero.mpr (lo.trans hi).ne',sub_ne_zero.mpr lo.ne'⟩

theorem ordered_ruler (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) :
    1 < d 0 / d 1 ∧ 0 < d 2 / d 1 ∧ d 2 / d 1 < 1 :=
  ⟨(one_lt_div (pos 1)).mpr hi,div_pos (pos 2) (pos 1),(div_lt_one (pos 1)).mpr lo⟩

theorem paper_coframe (spec : Spectrum d) :
    ∀ x ∈ zeroLocus (paperIdeal d), x ≠ 0 →
      SpatialCoframe (d 0 / d 1 : ℝ) (d 2 / d 1 : ℝ) x ((circuitColumns d).map (eval x)) :=
  fun x _ _ => circuit_spatial_coframe d spec x

/-- For the actual circuit every positive-dimensional component contains
a weighted orbit of the constant or cylindrical type. -/
theorem paper_orbit (spec : Spectrum d) (pivot : PaperPivot d)
    (sp : SimpleRuler (d 0 / d 1 : ℝ) 1 (d 2 / d 1 : ℝ))
    {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes) (pos : 0 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ Z : Ideal P, I ≤ Z ∧ Z.IsPrime ∧ MinimalPuncture (stateDeriv (circuitColumns d)) Z ∧
      OrbitTypes (d 0 / d 1 : ℝ) (d 2 / d 1 : ℝ) (circuitColumns d) Z ∧
      ∃ (y : ProjectiveReading Z) (e : (P ⧸ Z) ≃ₐ[ℂ] Polynomial ℂ),
        ∀ f, e (Ideal.Quotient.mkₐ ℂ Z f) = orbitPolynomial y.x f :=
  (circuit_data d pivot).exists_orbit q sp (paper_coframe spec) pos

variable {I : Ideal P} (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I))

/-- A generating frame in the paper's own quotient. No component
equations are added to identify its selected derivatives. -/
noncomputable def paperRowFrame (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    (pivot : PaperPivot d) (q : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) : LabelFrame (P ⧸ I) :=
  (circuit_data d pivot).frameOn (ordered_ruler pos lo hi).1 (ordered_ruler pos lo hi).2.1
    (ordered_ruler pos lo hi).2.2 (paper_coframe (ordered_simple pos lo hi)) q large

theorem paper_row_full : (paperRowFrame pos lo hi pivot q large).full :=
  (circuit_data d pivot).full_frame (ordered_ruler pos lo hi).1 (ordered_ruler pos lo hi).2.1
    (ordered_ruler pos lo hi).2.2 (paper_coframe (ordered_simple pos lo hi)) q large

include pos lo hi pivot q large in
theorem paper_row_incidence
    (center : OrderedMinor ((paperRowFrame pos lo hi pivot q large).change true)
      (d 2 / d 1) (d 0 / d 1)) :
    ∃ x ∈ zeroLocus I, x ≠ 0 ∧ CylinderReading x ((circuitColumns d).map (eval x)) :=
  (circuit_data d pivot).incidence (ordered_ruler pos lo hi).1 (ordered_ruler pos lo hi).2.1
    (ordered_ruler pos lo hi).2.2 (paper_coframe (ordered_simple pos lo hi)) q large center

def PaperRowTests (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
    (pivot : PaperPivot d) : Prop :=
  ∀ I : Ideal P, ∀ q : I ∈ (paperIdeal d).minimalPrimes,
    ∀ large : 3 < Algebra.trdeg ℂ (P ⧸ I),
      let G := paperRowFrame pos lo hi pivot q large
      Nonempty (OrderedMinor (G.change true) (d 2 / d 1) (d 0 / d 1)) ∧ G.localRows

theorem paper_dimension_from_rows (tests : PaperRowTests pos lo hi pivot) : DimensionBound d :=
  cone_dimension_from_coframe (circuit_data d pivot) (ordered_ruler pos lo hi).1
    (ordered_ruler pos lo hi).2.1 (ordered_ruler pos lo hi).2.2
    (paper_coframe (ordered_simple pos lo hi)) tests

/-- The bracket input has the precise argument order of exists_bracket_pivot.
The determinant and cylinder tests are requested only at unit product. -/
theorem ordered_dimension_from_rows
    (brackets : ∀ {d : Vec 3}, Spectrum d → ∀ {x : Fin 17 → ℂ},
      x ∈ zeroLocus (paperIdeal d) → x ≠ 0 → ∃ j : Fin 9, x (into17 (into15 j)) ≠ 0)
    (tests : ∀ d : Vec 3, ∀ pos : ∀ i, 0 < d i, ∀ lo : d 2 < d 1, ∀ hi : d 1 < d 0,
      (∏ i, d i) = 1 → PaperRowTests pos lo hi
        (fun _ => brackets (ordered_simple pos lo hi))) :
    ∀ d : Vec 3, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → DimensionBound d :=
  fun d pos lo hi vol => paper_dimension_from_rows pos lo hi _ (tests d pos lo hi vol)

end Ericksen.AppendixJ.Integration
