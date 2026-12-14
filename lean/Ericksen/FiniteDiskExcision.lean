import Ericksen.DiskZeroRemoval

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology

/-- Boundary winding equals the sum of all local indices for a continuous
field on the closed unit disk with a finite exact zero set in its interior.
Each integer may have either sign or be zero. -/
theorem finite_disk_excision (F : ℂ → ℂ) (Z : Finset ℂ) (i : ℂ → ℤ)
    (reg : ContinuousOn F (closedBall 0 1)) (zeros : ∀ z,z∈Z ↔ ‖z‖≤1 ∧ F z=0)
    (inside : ∀ z∈Z,‖z‖<1) (idx : ∀ z∈Z,planarLocalIndex F z (i z)) :
    hasCircleIndex (fun t=>F (circleMap 0 1 t)) (∑ z∈Z,i z) := by
  classical
  induction Z using Finset.induction_on generalizing F with
  | empty =>
    simpa using disk_boundary_index_zero F reg (fun z hz h=>Finset.not_mem_empty z ((zeros z).mpr ⟨hz,h⟩))
  | @insert p S fresh ih =>
    have ip:=inside p (Finset.mem_insert_self ..)
    obtain ⟨G,cG,zG,wG,rim⟩:=disk_remove_indexed_zero F S p i fresh reg zeros ip idx
    have remaining:=ih G cG zG (fun z hz=>inside z (Finset.mem_insert_of_mem hz)) wG
    have restored (t : ℝ) : (circleMap 0 1 t-p)^(i p)*G (circleMap 0 1 t)=F (circleMap 0 1 t) := by
      let z:=circleMap 0 1 t
      have n : z-p≠0 := sub_ne_zero.mpr (fun eq=>by
        have len : ‖z‖=1:=by simp [z]
        rw [eq] at len;exact ip.ne len)
      change (z-p)^(i p)*G z=F z
      rw [rim _ (by simp [z]),zpow_neg,mul_left_comm,mul_inv_cancel₀ (zpow_ne_zero _ n),mul_one]
    rw [Finset.sum_insert fresh]
    simpa only [restored] using circle_index_product (circle_index_outer_power p ip (i p)) remaining

/-- A finite family of strictly negative local indices forces strictly
negative outer winding provided at least one zero occurs. -/
theorem finite_disk_negative_indices (F : ℂ → ℂ) (Z : Finset ℂ) (i : ℂ → ℤ)
    (reg : ContinuousOn F (closedBall 0 1)) (zeros : ∀ z,z∈Z ↔ ‖z‖≤1 ∧ F z=0)
    (inside : ∀ z∈Z,‖z‖<1) (idx : ∀ z∈Z,planarLocalIndex F z (i z))
    (nonempty : Z.Nonempty) (neg : ∀ z∈Z,i z<0) :
    ∃ k : ℤ,k<0 ∧ hasCircleIndex (fun t=>F (circleMap 0 1 t)) k :=
  ⟨_,Finset.sum_neg neg nonempty,finite_disk_excision F Z i reg zeros inside idx⟩

end
end Ericksen.Plane.Dilation
