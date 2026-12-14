import Ericksen.PhysicalLevelActions
import Ericksen.MarkedRotationPose

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The three positive cyclic products in the standard oriented Cartesian basis. -/
theorem basis_cyclic_products :
    crossProduct (basisVector 1 : V) (basisVector 2) = basisVector 0 ∧
    crossProduct (basisVector 2 : V) (basisVector 0) = basisVector 1 ∧
    crossProduct (basisVector 0 : V) (basisVector 1) = basisVector 2 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp (config := {decide := true}) [basisVector,cross_apply]

/-- A cyclic triple of angular parts in the Euclidean motion algebra either vanishes
or forms the columns of one positively oriented orthogonal matrix. -/
theorem cyclic_spin_frame {a b c : V} (bc : crossProduct b c=a)
    (ca : crossProduct c a=b) (ab : crossProduct a b=c) :
    (a=0 ∧ b=0 ∧ c=0) ∨ ∃ Q : Mat, Q.transpose*Q=1 ∧ Q.det=1 ∧
      Q.mulVec (basisVector 0)=a ∧ Q.mulVec (basisVector 1)=b ∧ Q.mulVec (basisVector 2)=c := by
  by_cases zero : a=0
  · left
    exact ⟨zero,by rw [←ca,zero,map_zero],by rw [←ab,zero,LinearMap.map_zero₂]⟩
  right
  have eq₁ := triple_product_permutation a b c
  have eq₂ := triple_product_permutation b c a
  rw [bc,ca] at eq₁
  rw [ca,ab] at eq₂
  have perp : dotProduct b c=0 := by rw [←ab];exact dot_cross_self _ _
  have nc := cross_dot_cross b c b c
  rw [bc,perp,dotProduct_comm c b,perp] at nc
  have nz : dotProduct a a ≠ 0 := fun h => zero (dotProduct_self_eq_zero.mp h)
  rw [←eq₂,←eq₁] at nc
  have unit : dotProduct a a=1 := by
    apply (mul_eq_zero.mp (show dotProduct a a*(dotProduct a a-1)=0 by nlinarith only [nc])).resolve_left nz
      |> sub_eq_zero.mp
  obtain ⟨Q,orth,det,e₁,e₂⟩:=rotation_frame_of_pair b c (eq₁ ▸ unit) (by linarith) perp
  refine ⟨Q,orth,det,?_,e₁,e₂⟩
  rw [←basis_cyclic_products.1,←proper_cross_image Q orth det,e₁,e₂,bc]
end
end Ericksen.Variable
