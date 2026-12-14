import Ericksen.LiftedMixedExclusion
import Ericksen.TransverseSpeed

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Linear increment of a unit-rate proper Euclidean generator. -/
def properIncrement (Y : Generator 1) : V →L[ℝ] V:=ContinuousLinearMap.id ℝ V+Y.rotation

/-- The normalized Cartesian zoom keeps both the dilation and the rotation
in the first increment, at arbitrary translations of the base. -/
theorem proper_zoom_velocity (Y : Generator 1) (p x : V) (ε : ℝ) :
    Y.field (p+ε • x)=Y.field p+ε • properIncrement Y x := by
  simp [Generator.field,properIncrement,map_add,map_smul,smul_add];abel

/-- Relative to the actual center the velocity is the linear increment
applied to the centered radius vector. -/
theorem proper_center_increment (Y : Generator 1) (q x : V) (cen : Y.field q=0) :
    Y.field x=properIncrement Y (x-q):=proper_centered_velocity Y q x cen

/-- The Euclidean square of a proper increment is the sum of the radial
and rotational squares, with the cross terms cancelling by skew symmetry. -/
theorem proper_increment_square (Y : Generator 1) (v : V) :
    dot (properIncrement Y v) (properIncrement Y v)=dot v v+dot (Y.rotation v) (Y.rotation v) := by
  change dotProduct (v+Y.rotation v) (v+Y.rotation v)=_
  change dotProduct (v+Y.rotation v) (v+Y.rotation v)=dotProduct v v+dotProduct (Y.rotation v) (Y.rotation v)
  simp only [dotProduct_add,add_dotProduct]
  have sk:=Y.skew v v
  change dotProduct _ _+dotProduct _ _=0 at sk
  linarith

/-- The unit-rate increment has trivial kernel for every skew rotation. -/
theorem proper_increment_injective (Y : Generator 1) : Function.Injective (properIncrement Y) := by
  apply (injective_iff_map_eq_zero (properIncrement Y)).mpr
  intro v eq
  have h:=proper_increment_square Y v
  rw [eq] at h
  change dotProduct 0 0=dotProduct v v+dotProduct (Y.rotation v) (Y.rotation v) at h
  rw [zero_dotProduct] at h
  have positive (u : V) : 0≤dotProduct u u:=Finset.sum_nonneg fun i _=>mul_self_nonneg _
  exact dotProduct_self_eq_zero.mp (by linarith [positive v,positive (Y.rotation v)])

/-- Off-pole displacement implies nonzero transverse speed variation, also
when the dilation contributes to the original base velocity. -/
theorem proper_increment_accel (Y : Generator 1) (v : V) :
    Y.rotation (properIncrement Y v)=0 ↔ Y.rotation v=0 := by
  have comm : Y.rotation (properIncrement Y v)=properIncrement Y (Y.rotation v):=Y.rotation.map_add _ _
  rw [comm,←(properIncrement Y).map_zero, (proper_increment_injective Y).eq_iff]
  simp

/-- The two Cartesian product norms of displacement and proper increment
are uniformly comparable, with constants depending only on the spin. -/
theorem proper_increment_comparison (Y : Generator 1) :
    ∃ k : ℝ,0<k ∧ ∀ v : V,‖properIncrement Y v‖≤k*‖v‖ ∧ ‖v‖≤k*‖properIncrement Y v‖ := by
  let e:V ≃L[ℝ] V:=(LinearEquiv.ofBijective (properIncrement Y).toLinearMap
    ⟨proper_increment_injective Y,LinearMap.surjective_of_injective (f:=(properIncrement Y).toLinearMap) (proper_increment_injective Y)⟩).toContinuousLinearEquiv
  let k:=‖properIncrement Y‖+‖(e.symm : V →L[ℝ] V)‖+1
  have a : ‖properIncrement Y‖≤k:=by dsimp [k];linarith [norm_nonneg (e.symm : V →L[ℝ] V)]
  have b : ‖(e.symm : V →L[ℝ] V)‖≤k:=by dsimp [k];linarith [norm_nonneg (properIncrement Y)]
  refine ⟨k,by dsimp [k];positivity,fun v=>⟨((properIncrement Y).le_opNorm v).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _)),?_⟩⟩
  have h:=e.symm.toContinuousLinearMap.le_opNorm (e v)
  rw [e.symm.coe_coe,e.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end
end Ericksen.Plane.Dilation
