import Ericksen.SphereRadialDerivatives

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Reconstruction from the three scalar projections on orthonormal rows. -/
theorem sphere_row_expansion (E : Mat) (orth : E.transpose*E=1) (v : V) :
    v=dot v (E 0) • E 0 + dot v (E 1) • E 1 + dot v (E 2) • E 2 := by
  have h : E.transpose.mulVec (E.mulVec v)=v:=by rw [mulVec_mulVec,orth,one_mulVec]
  funext i
  rw [←congrFun h i]
  change (∑ j,E j i * dotProduct (E j) v)=_ 
  simp only [Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [show ∀ j,dot v (E j)=dotProduct (E j) v from fun j=>dotProduct_comm ..];ring

/-- The coefficient of the second tangent row in the derivative of the
first tangent row in angular direction i. -/
def sphereConnection (T : V → Mat) (p : V) (i : Fin 2) (x : V) :=
  dot (Tilt.dir (sphereField T p i) (fun y=>coneFrame T p y 1) x) (coneFrame T p x 2)

/-- Derivatives of both tangent rows from orthonormality and the differential
of the radial row. The minus radial term records the curvature of the sphere. -/
theorem sphere_connection_rows (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j, ContDiffAt ℝ 2 (fun y=>T y i j) x) (i : Fin 2) :
    let B:=coneFrame T p
    let X:=sphereField T p i
    let c:=sphereConnection T p i x
    Tilt.dir X (fun z=>B z 1) x=(if i=0 then -(B x 0) else 0)+c • B x 2 ∧
    Tilt.dir X (fun z=>B z 2) x=(if i=1 then -(B x 0) else 0)-c • B x 1 := by
  intro B X c
  have R:=cone_frame_regular T p x hr hv reg
  have o:=(cone_frame_orthogonal T p x hr hv).1
  have so : ∀ᶠ z in 𝓝 x,(B z).transpose*B z=1 := by
    filter_upwards [((cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)),
      (R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv))] with z a b
    exact (cone_frame_orthogonal T p z a b).1
  let D:=fun j : Fin 3=>Tilt.dir X (fun z=>B z j) x
  have skew (j k : Fin 3) : dot (D j) (B x k)+dot (D k) (B x j)=0 := by
    have eq : (fun z=>dot (B z j) (B z k))=ᶠ[𝓝 x] fun _=>if j=k then 1 else 0 :=
      so.mono fun z h=>sphere_row_dot h j k
    have h:=Tilt.dot_derivative X (fun z=>B z j) (fun z=>B z k)
      ((R.2.2.2 j).differentiableAt (by decide)) ((R.2.2.2 k).differentiableAt (by decide))
    rw [Tilt.along_eq eq] at h
    change _=dot (D j) (B x k)+dot (B x j) (D k) at h
    rw [show dot (B x j) (D k)=dot (D k) (B x j) from dotProduct_comm ..] at h
    simpa [along] using h.symm
  have d0 : D 0=B x i.succ := (sphere_radial_derivatives T p x hr hv i).2
  have d10:=skew 1 0;have d20:=skew 2 0;have d11:=skew 1 1;have d22:=skew 2 2;have d21:=skew 2 1
  change dot (D 2) (B x 1)+c=0 at d21
  rw [d0,sphere_row_dot o] at d10 d20
  have ort : (B x).transpose*B x=1:=o
  have exp1:=sphere_row_expansion (B x) ort (D 1)
  have exp2:=sphere_row_expansion (B x) ort (D 2)
  rw [show dot (D 1) (B x 1)=0 by linarith,zero_smul,add_zero] at exp1
  rw [show dot (D 2) (B x 2)=0 by linarith,zero_smul,add_zero,show dot (D 2) (B x 1)= -c by linarith] at exp2
  change D 1=_ ∧ D 2=_
  change dot (D 1) (B x 0)+(if i.succ=1 then 1 else 0)=0 at d10
  change dot (D 2) (B x 0)+(if i.succ=2 then 1 else 0)=0 at d20
  rw [eq_neg_of_add_eq_zero_left d10] at exp1
  rw [eq_neg_of_add_eq_zero_left d20] at exp2
  fin_cases i <;> simpa [sub_eq_add_neg] using And.intro exp1 exp2

end
end Ericksen.Plane.Dilation
