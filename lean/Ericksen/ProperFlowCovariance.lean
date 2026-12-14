import Ericksen.ProperSectionFlow

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The linear part of a proper flow step is unchanged by shifting the origin
and passing between the two units of Cartesian length. -/
theorem proper_zoom_step_derivative (s : OrbitSection) (Y : Generator 1) (q : V) (h : ℝ) (x : V)
    (nz : s.scale≠0) :
    HasFDerivAt (fun w=>zoomAt s.origin s.scale (properRay Y q (undilate s.origin s.scale w) h))
      (Real.exp h • linearPart (sphereRotation 0 Y.spin) h) x := by
  have a : HasFDerivAt (undilate s.origin s.scale) (s.scale • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul s.scale).const_add _
  have eq:=((((proper_ray_position Y q h _).comp x a).sub_const s.origin).const_smul s.scale⁻¹)
  convert eq using 1
  ext v i
  simp [ContinuousLinearMap.comp_apply,smul_smul,nz,mul_left_comm]

/-- Time translation of the entire section chart is a common ambient
similarity. The identity holds for every label and every time. -/
theorem proper_flow_shift (s : OrbitSection) (Y : Generator 1) (q : V) (w : V) (h : ℝ) (nz : s.scale≠0) :
    properSectionFlow s Y q (w+h • basisVector 2)=
      zoomAt s.origin s.scale (properRay Y q (undilate s.origin s.scale (properSectionFlow s Y q w)) (s.scale*h)) := by
  have proj : orbitProjection (w+h • basisVector 2)=orbitProjection w:=by
    funext j;fin_cases j <;> simp [orbitProjection,basisVector,Matrix.cons_val,Fin.succ]
  have last : (w+h • basisVector 2 : V) 2=w 2+h:=by simp [basisVector]
  rw [proper_flow_restored _ _ _ _ nz]
  simp only [properSectionFlow,proj,last,mul_add,add_comm (s.scale*w 2),proper_ray_add]

/-- At any time the derivative matrix consists of the three section columns
multiplied by the physical rotation and common dilation. -/
theorem proper_flow_jac_transport (s : OrbitSection) (Y : Generator 1) (q : V) (x : P) (h : ℝ) (nz : s.scale≠0)
    (reg : ContDiffAt ℝ 1 s.position x) :
    let y:=sliceMap x
    chartJac (properSectionFlow s Y q) (y+h • basisVector 2)=Real.exp (s.scale*h) •
      (rotationMatrix (sphereRotation 0 Y.spin) (s.scale*h)*chartJac (properSectionFlow s Y q) y) := by
  let F:=properSectionFlow s Y q;let y:=sliceMap x
  have d0 : DifferentiableAt ℝ F y:=(proper_flow_regular s Y q y 1 (by simpa only [y,labels_slice] using reg)).differentiableAt le_rfl
  have proj : orbitProjection (y+h • basisVector 2)=x:=by
    funext i;fin_cases i <;> simp [y,sliceMap,orbitProjection,basisVector,Matrix.cons_val,Fin.succ]
  have d1 : DifferentiableAt ℝ F (y+h • basisVector 2):=(proper_flow_regular s Y q _ 1 (by simpa only [proj] using reg)).differentiableAt le_rfl
  have l:=d1.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (h • basisVector 2))
  have r:=(proper_zoom_step_derivative s Y q (s.scale*h) (F y) nz).comp y d0.hasFDerivAt
  have e:=l.unique (r.congr_of_eventuallyEq (Eventually.of_forall fun z=>proper_flow_shift s Y q z h nz))
  dsimp only
  rw [chartJac_eq d1,chartJac_eq d0]
  ext i j
  change fderiv ℝ F _ (basisVector j) i=Real.exp _*((rotationMatrix _ _).mulVec ((jac F y).transpose j)) i
  rw [matrix_action]
  exact congrFun (DFunLike.congr_fun e (basisVector j)) i

/-- The actual normalized Cartesian current of the full metric acting on
the source velocity. Its parallel part contributes the time flux. -/
def properStressCurrent (F : V → V) (s : OrbitSection) (Y : Generator 1) (z : V) : V :=
  let p:=undilate s.origin s.scale z
  (pullMetric F p).mulVec (Y.field p)

/-- The genuine flow chart and Cartesian metric current satisfy cubic
Piola transport directly from infinitesimal physical matching. -/
theorem proper_section_piola (s : OrbitSection) (Y D : Generator 1) (q p : V)
    (cy : Y.field q=0) (cd : D.field p=0) (F : V → V) (x : P) (nz : s.scale≠0)
    (reg : ContDiffAt ℝ 1 s.position x)
    (law : ∀ᶠ z in 𝓝 (physicalPoint s x),DifferentiableAt ℝ F z ∧ fderiv ℝ F z (Y.field z)=D.field (F z)) :
    let H:=properSectionFlow s Y q;let J:=properStressCurrent F s Y;let y:=sliceMap x
    ∀ᶠ h in 𝓝 (0:ℝ),piolaFlux H J (y+h • basisVector 2)=Real.exp (3*s.scale*h) • piolaFlux H J y := by
  dsimp only
  apply proper_piola_transport _ _ _ _ (fun h=>rotationMatrix (sphereRotation 0 Y.spin) (s.scale*h))
  have lim : Tendsto (fun h : ℝ=>s.scale*h) (𝓝 0) (𝓝 0):=by simpa using ((continuous_const.mul continuous_id).continuousAt (x:= (0:ℝ)) : ContinuousAt (fun h : ℝ=>s.scale*h) 0).tendsto
  filter_upwards [lim.eventually (proper_ray_stress_transport Y D q p cy cd F (physicalPoint s x) law)] with h ch
  refine ⟨rotation_det _ _,proper_flow_jac_transport s Y q x h nz reg,?_⟩
  have proj : orbitProjection (sliceMap x+h • basisVector 2)=x:=by
    funext j;fin_cases j <;> simp [orbitProjection,sliceMap,basisVector,Matrix.cons_val,Fin.succ]
  have last : (sliceMap x+h • basisVector 2 : V) 2=h:=by simp [sliceMap,basisVector,Matrix.cons_val,Fin.succ]
  simpa only [properStressCurrent,proper_flow_restored _ _ _ _ nz,proj,last,time_slice,labels_slice,mul_zero,(proper_ray_time Y q _ cy 0).1] using ch

end
end Ericksen.Plane.Dilation
