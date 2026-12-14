import PaperExact
import AppendixJ.AnyLabels

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 230000

variable {d : Vec 3} (pos : ∀ i, 0 < d i) (simple : Function.Injective d)
include pos simple

/-- J.S1 in the original seventeen coordinates. The entries may be given
in any order. Only the ratios enter the coframe, so no condition on
their product is needed here. -/
theorem paper_dimension :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) ≤ 3 := by
  have xy := simple.ne (by decide : (0 : Fin 3) ≠ 1)
  have xz := simple.ne (by decide : (0 : Fin 3) ≠ 2)
  have yz := simple.ne (by decide : (1 : Fin 3) ≠ 2)
  have spec : Spectrum d :=
    ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr xy,sub_ne_zero.mpr xz,sub_ne_zero.mpr yz⟩
  have cover : PaperPivot d := fun _ => exists_bracket_pivot spec
  have hs := div_pos (pos 0) (pos 1)
  have hu := div_pos (pos 2) (pos 1)
  refine Unordered.dimension_any_labels (circuit_data d cover) hs hu ?_ (paper_coframe spec)
  have a : d 0 / d 1 ≠ 1 := mt (div_eq_one_iff_eq (pos 1).ne').mp xy
  have b : d 2 / d 1 ≠ 1 := mt (div_eq_one_iff_eq (pos 1).ne').mp yz.symm
  have c : d 2 / d 1 ≠ d 0 / d 1 := mt (div_left_inj' (pos 1).ne').mp xz.symm
  exact ⟨by exact_mod_cast hs.ne',one_ne_zero,by exact_mod_cast hu.ne',
    by exact_mod_cast a,by exact_mod_cast b.symm,by exact_mod_cast c⟩

/-- The same bound holds on every quotient by a larger ideal,
in particular on every component and on the reduced cone. -/
theorem paper_quotient_dimension {I : Ideal StateRing} (inc : paperIdeal d ≤ I) :
    Algebra.trdeg ℂ (StateRing ⧸ I) ≤ 3 :=
  (Jet.quotient_dimension inc).trans (paper_dimension pos simple)

theorem paper_krull_dimension {I : Ideal StateRing} (inc : paperIdeal d ≤ I) :
    ringKrullDim (StateRing ⧸ I) ≤ 3 := by
  apply dimension_of_component_trdeg (K := ℂ) I 3
  exact fun _ q => paper_quotient_dimension pos simple (inc.trans q.1.2)

/-- This includes the vertex and intersections of components. -/
theorem paper_point_dimension {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus (paperIdeal d)) :
    pointDimension (paperIdeal d) x hx ≤ 3 :=
  (point_bound_iff_components (paperIdeal d) x hx 3).mpr
    (fun _ q _ => paper_krull_dimension pos simple q.1.2)

omit pos simple in
/-- The ordered route through the six or eight test points also closes
directly, without using the change of labels for the constant states. -/
theorem ordered_paper_dimension (d : Vec 3) (p : ∀ i, 0 < d i)
    (lo : d 2 < d 1) (hi : d 1 < d 0) : DimensionBound d :=
  dimension_from_sections p lo hi Contact.sections

end
end Ericksen.AppendixJ.Integration
