import PaperPlus
import AppendixJ.MinusTasks

namespace Ericksen.AppendixJ.Integration
open Ericksen Frame Compatibility MvPolynomial Local Plane
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 320000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0)
include pos lo hi

theorem coefficient_bound_at_spectrum (data : Minus.AtSpectrum (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  apply trdeg_from_minimal
  intro I q
  by_contra! large
  letI := q.1.1
  obtain ⟨x,hx,_,m,a,b,nz,rfl,_⟩ := paper_cylinder_incidence pos lo hi q large
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  have cyl := Third.component_orbit (circuit_data d (paper_coverage pos lo hi)) hs hu lt
    (paper_coframe (ordered_simple pos lo hi)) q large hx
  apply not_le_of_gt large
  exact Minus.fixed_bound _ (ordered_frame_full pos lo hi q large) rfl hs hu lt data nz cyl

theorem coefficient_bound_off_progression
    (off : (d 2 / d 1)*(d 0 / d 1) ≠ 1)
    (data : Sweep.sixOrders Minus.Outer (d 0 / d 1) (d 2 / d 1)) : DimensionBound d := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  exact coefficient_bound_at_spectrum pos lo hi (Minus.away_orders hs hu lt off data)

theorem coefficient_bound_on_progression
    (outer : Minus.Outer (d 0/d 1) (d 2/d 1) ∧ Minus.Outer (1/(d 0/d 1)) ((d 2/d 1)/(d 0/d 1)) ∧
      Minus.Outer (d 2/d 1) (d 0/d 1) ∧ Minus.Outer (1/(d 2/d 1)) ((d 0/d 1)/(d 2/d 1)))
    (middle : Minus.Middle ((d 2/d 1)/(d 0/d 1)) (1/(d 0/d 1)) ∧
      Minus.Middle ((d 0/d 1)/(d 2/d 1)) (1/(d 2/d 1))) : DimensionBound d := by
  obtain ⟨hs,hu,lt⟩ := ordered_ruler pos lo hi
  exact coefficient_bound_at_spectrum pos lo hi (Minus.middle_orders hs hu lt outer middle)

theorem dimension_from_coefficients (data : Minus.Tasks) : DimensionBound d :=
  reduced_dimension pos lo hi (Minus.reduce data)

omit pos lo hi in
theorem ordered_dimension_from_coefficients (data : Minus.Tasks) :
    ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e :=
  ordered_dimension_from_reduced (Minus.reduce data)

end
end Ericksen.AppendixJ.Integration
