import Ericksen.PhysicalOrbitSection
import Ericksen.ScaledForceTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- A physical map matching the generators intertwines their flows at every finite time. -/
theorem punctured_ray_match (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedMatched F Y D q p)
    (nx : x≠q) (t : ℝ) : F (properRay Y q x t)=properRay D p (F x) t := by
  apply proper_trajectory_unique D p cd isOpen_univ isPreconnected_univ (mem_univ 0)
    (a:=fun s=>F (properRay Y q x s)) (b:=properRay D p (F x)) _ _ _ (mem_univ t)
  · intro s _;have pt:=data _ (orbit_centered_time Y q x s nx).1
    exact pt.2.2 ▸ (pt.2.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (proper_ray_time Y q x cy s).2
  · exact fun s _=>(proper_ray_time D p _ cd s).2
  · dsimp only;rw [(proper_ray_time Y q x cy 0).1,(proper_ray_time D p _ cd 0).1]

/-- At a noncentral point and arbitrary time the physical Gram transforms by orthogonal conjugation. -/
theorem finite_ray_metric (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedMatched F Y D q p)
    (nx : x≠q) (t : ℝ) :
    pullMetric F (properRay Y q x t)=BlockStress.conjugate (rotationMatrix (sphereRotation 0 Y.spin) t) (pullMetric F x) := by
  let Q:=rotationMatrix (sphereRotation 0 Y.spin) t;let R:=rotationMatrix (sphereRotation 0 D.spin) t
  let A:=chartJac F (properRay Y q x t);let B:=chartJac F x
  have mat : A*Q=R*B:=proper_jacobian_transport Y D q p t F x
    ((eventually_ne_nhds nx).mono fun w nw=>punctured_ray_match F Y D q p w cy cd data nw t)
    ((data _ nx).2.1.differentiableAt (by decide)) ((data _ (orbit_centered_time Y q x t nx).1).2.1.differentiableAt (by decide))
  have back : A=R*B*Q.transpose:=by rw [←mat,Matrix.mul_assoc,mul_eq_one_comm.mp (orthogonal _ _),mul_one]
  change A.transpose*A=Q*(B.transpose*B)*Q.transpose
  rw [back,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc R.transpose R,orthogonal,R,one_mul]

/-- The physical force scales inversely with length all along the punctured orbit.
Only C² regularity and velocity matching enter. -/
theorem finite_ray_force (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedMatched F Y D q p)
    (nx : x≠q) (t : ℝ) :
    Real.exp t • divergence (pullMetric F) (properRay Y q x t)=
      linearPart (sphereRotation 0 Y.spin) t (divergence (pullMetric F) x) := by
  rw [←proper_ray_factor,←matrix_action]
  apply scaled_motion_force _ (properRigidPart Y q t) _ _ (pullMetric_diff F (data _ nx).2.1)
  · rw [proper_ray_factor];exact pullMetric_diff F (data _ (orbit_centered_time Y q x t nx).1).2.1
  · filter_upwards [eventually_ne_nhds nx] with w nw
    rw [proper_ray_factor];exact finite_ray_metric F Y D q p w cy cd data nw t

/-- The Euler mismatch itself scales as a displacement at every finite time. -/
theorem finite_ray_mismatch (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedLocalPlacement F Y D q)
    (nx : x≠q) (t : ℝ) :
    let Z:=eulerMismatchField F q p
    Z (properRay Y q x t)=Real.exp t • linearPart (sphereRotation 0 Y.spin) t (Z x) := by
  intro Z
  let X:=properRay Y q x
  have flow := proper_trajectory_unique Y q cy isOpen_univ isPreconnected_univ (mem_univ 0)
    (a:=fun s=>q+Z (X s)) (b:=properRay Y q (q+Z x)) (by
      intro s _;have ns:=(orbit_centered_time Y q x s nx).1
      have pt:=data _ ns
      have der:=((euler_mismatch_regular F q p _ pt.1).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s (proper_ray_time Y q x cy s).2
      rw [euler_mismatch_transport F Y D q p _ cy cd pt.1
        ((eventually_ne_nhds ns).mono fun w nw=>(data w nw).2.1)
        ((eventually_ne_nhds ns).mono fun w nw=>(data w nw).2.2)] at der
      simpa only [proper_centered_velocity Y q _ cy,add_sub_cancel_left] using der.const_add q)
    (fun s _=>(proper_ray_time Y q _ cy s).2)
    (by dsimp only [X];rw [(proper_ray_time Y q x cy 0).1,(proper_ray_time Y q _ cy 0).1]) (mem_univ t)
  change q+Z (X t)=properRay Y q (q+Z x) t at flow
  exact add_left_cancel (by simpa only [properRay,add_sub_cancel_left] using flow : q+Z (X t)=_)

/-- The product of the inverse-scale force with the length-scale mismatch is invariant. -/
theorem finite_ray_force_work (F : V→V) (Y D : Generator 1) (q p x : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : puncturedMatched F Y D q p)
    (vol : ∀ w,w≠q → (chartJac F w).det=1) (nx : x≠q) (t : ℝ) :
    let Z:=eulerMismatchField F q p;let f:=divergence (pullMetric F);let w:=properRay Y q x t
    dot (f w) (Z w)=dot (f x) (Z x) := by
  intro Z f w
  have law : puncturedLocalPlacement F Y D q:=fun z nz=>⟨(data z nz).2.1,vol z nz,(data z nz).2.2⟩
  have a:=finite_ray_force F Y D q p x cy cd data nx t
  have b:=finite_ray_mismatch F Y D q p x cy cd law nx t
  change Z w=_ at b
  rw [b];change dotProduct (f w) (Real.exp t • _)=_
  rw [dotProduct_smul,←smul_dotProduct]
  change dot (Real.exp t • f w) _=_
  rw [show Real.exp t • f w=_ from a,dot_preserved]

end
end Ericksen.Plane.Dilation
