import Ericksen.LevelSphereRotation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A source rotation about the center of a pure dilation commutes with
that dilation everywhere. Its velocity is perpendicular to the dilation
velocity even when the center is translated away from the origin. -/
theorem sphere_rotation_commutes {k : ℝ} (D : Generator k) (p A : V)
    (pure : D.spin=0) (center : D.field p=0) (y : V) :
    bracket D.field (sphereRotation p A).field y=0 ∧ dot (D.field y) ((sphereRotation p A).field y)=0 := by
  let L:=(crossProduct A).toContinuousLinearMap
  have no (z : V) : D.rotation z=0:=by rw [D.rotation_eq_cross,pure];simp
  have c : k • p+D.translation=0:=by simpa [Generator.field,no] using center
  have d : D.field=fun z=>k • (z-p):=by
    funext z;rw [Generator.field,no,add_zero,smul_sub,eq_neg_of_add_eq_zero_right c];rfl
  have z : (sphereRotation p A).field=fun y=>L (y-p):=funext (sphere_rotation_field p A)
  have diff : HasFDerivAt (fun x : V=>x-p) (ContinuousLinearMap.id ℝ V) y:=(hasFDerivAt_id _).sub_const _
  have zr : HasFDerivAt (fun x : V=>L (x-p)) L y := by simpa using L.hasFDerivAt.comp y diff
  have dr := (diff.const_smul k).fderiv
  rw [d,z]
  constructor
  · rw [bracket,zr.fderiv,dr]
    simp
  · change dotProduct (k • (y-p)) (crossProduct A (y-p))=0
    rw [smul_dotProduct,dot_cross_self];simp

/-- Wherever the centered rotation moves, its velocity and that of the
nonzero-rate dilation are linearly independent over the reals. -/
theorem sphere_rotation_independent {k : ℝ} (D : Generator k) (p A y : V)
    (nk : k≠0) (pure : D.spin=0) (center : D.field p=0) (moves : (sphereRotation p A).field y≠0) :
    ∀ a b : ℝ,a • D.field y+b • (sphereRotation p A).field y=0 → a=0 ∧ b=0 := by
  let Z:=(sphereRotation p A).field y
  obtain ⟨o,_,unique,_⟩:=D.unique_center nk
  have nd : D.field y≠0:=by
    intro dy
    have yp : y=p:=(unique y dy).trans (unique p center).symm
    apply moves;rw [yp,sphere_rotation_field,sub_self,map_zero]
  have norm : dotProduct (D.field y) (D.field y)≠0:=dotProduct_self_eq_zero.not.mpr nd
  have orth : dotProduct Z (D.field y)=0:=(dotProduct_comm ..).trans (sphere_rotation_commutes D p A pure center y).2
  intro a b eq
  have h:=congrArg (fun w : V=>dotProduct w (D.field y)) eq
  change dotProduct (a • D.field y+b • Z) _=dotProduct 0 _ at h
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,orth,smul_zero,add_zero,zero_dotProduct] at h
  have az:=(mul_eq_zero.mp h).resolve_right norm
  rw [az,zero_smul,zero_add] at eq
  exact ⟨az,(smul_eq_zero.mp eq).resolve_right moves⟩

end
end Ericksen.Plane.Dilation
