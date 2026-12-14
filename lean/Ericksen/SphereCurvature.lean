import Ericksen.SphereConnection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Commuting the Cartesian derivatives of a vector-valued function gives
its derivative along the Lie bracket. -/
theorem sphere_vector_commutator (X Y f : V → V) (x : V) (df : ContDiffAt ℝ 2 f x)
    (dX : DifferentiableAt ℝ X x) (dY : DifferentiableAt ℝ Y x) :
    Tilt.dir X (Tilt.dir Y f) x-Tilt.dir Y (Tilt.dir X f) x=fderiv ℝ f x (bracket X Y x) := by
  have d:=(df.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have sym:=df.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (X x) (Y x)
  unfold Tilt.dir bracket
  simp only [fderiv_clm_apply d dY,fderiv_clm_apply d dX,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [sym];abel

/-- The physical angular fields and their connection coefficients are
Cartesian differentiable wherever radius and angular speed are positive. -/
theorem sphere_connection_regular (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j, ContDiffAt ℝ 2 (fun y=>T y i j) x) (i : Fin 2) :
    DifferentiableAt ℝ (sphereField T p i) x ∧ DifferentiableAt ℝ (sphereConnection T p i) x := by
  have R:=(cone_frame_regular T p x hr hv reg).2.2.2
  have dX:=((cone_radial_regular p x hr).1.smul (R i.succ)).differentiableAt (by decide : (1:WithTop ℕ∞)≤2)
  have dA:=((R 1).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have du : DifferentiableAt ℝ (Tilt.dir (sphereField T p i) (fun z=>coneFrame T p z 1)) x:=dA.clm_apply dX
  have dt:=(R 2).differentiableAt (by decide)
  refine ⟨dX,?_⟩
  change DifferentiableAt ℝ (fun z=>∑ j,(Tilt.dir _ _ z) j*(coneFrame T p z 2) j) x
  exact DifferentiableAt.sum fun j _=>(differentiableAt_pi.mp du j).mul (differentiableAt_pi.mp dt j)

/-- Exact angular Lie bracket at the physical radius, with both connection coefficients. -/
theorem sphere_angular_bracket (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j, ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    let X:=sphereField T p 0
    let Y:=sphereField T p 1
    bracket X Y x= -(sphereConnection T p 0 x) • X x-(sphereConnection T p 1 x) • Y x := by
  intro X Y
  let B:=coneFrame T p
  have dr:=((cone_radial_regular p x hr).1).differentiableAt (by decide)
  have R:=(cone_frame_regular T p x hr hv reg).2.2.2
  have a:=Tilt.dir_smul X (fun z=>B z 2) (coneRadius p) dr ((R 2).differentiableAt (by decide))
  have b:=Tilt.dir_smul Y (fun z=>B z 1) (coneRadius p) dr ((R 1).differentiableAt (by decide))
  change Tilt.dir X Y x-Tilt.dir Y X x=_
  change Tilt.dir X Y x=_ at a;change Tilt.dir Y X x=_ at b
  rw [a,b,(sphere_radial_derivatives T p x hr hv 0).1,(sphere_radial_derivatives T p x hr hv 1).1,
    (sphere_connection_rows T p x hr hv reg 0).2,(sphere_connection_rows T p x hr hv reg 1).1]
  simp [X,Y,B,sphereField,smul_smul,mul_comm]

/-- Unit positive Gaussian curvature in the physical angular fields,
obtained by commuting the Cartesian derivatives of the first tangent row. -/
theorem sphere_gauss_equation (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j, ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    let X:=sphereField T p 0
    let Y:=sphereField T p 1
    let α:=sphereConnection T p 0
    let β:=sphereConnection T p 1
    along X β x-along Y α x= -1-(α x)^2-(β x)^2 := by
  intro X Y α β
  let B:=coneFrame T p
  let n:=fun z=>B z 1
  let t:=fun z=>B z 2
  have R:=(cone_frame_regular T p x hr hv reg).2.2.2
  have dx:=(sphere_connection_regular T p x hr hv reg 0).1
  have dy:=(sphere_connection_regular T p x hr hv reg 1).1
  have dn:=((R 1).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dt:=(R 2).differentiableAt (by decide)
  have eqX:=Tilt.dot_derivative X (Tilt.dir Y n) t (dn.clm_apply dy) dt
  have eqY:=Tilt.dot_derivative Y (Tilt.dir X n) t (dn.clm_apply dx) dt
  change along X β x=_ at eqX;change along Y α x=_ at eqY
  have cot:=sphere_vector_commutator X Y n x (R 1) dx dy
  rw [sphere_angular_bracket T p x hr hv reg,map_sub,map_smul,map_smul] at cot
  have proj:=congrArg (fun z=>dotProduct z (t x)) cot
  change dotProduct (_-_) (t x)=dotProduct (_-_) (t x) at proj
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct] at proj
  change dot (Tilt.dir X (Tilt.dir Y n) x) (t x)-dot (Tilt.dir Y (Tilt.dir X n) x) (t x)=(-α x)*(α x)-(β x)*(β x) at proj
  have h0:=sphere_connection_rows T p x hr hv reg 0
  have h1:=sphere_connection_rows T p x hr hv reg 1
  change Tilt.dir X n x=_ ∧ Tilt.dir X t x=_ at h0
  change Tilt.dir Y n x=_ ∧ Tilt.dir Y t x=_ at h1
  have o:=(cone_frame_orthogonal T p x hr hv).1
  have ij (i j : Fin 3): dotProduct (B x i) (B x j)=if i=j then 1 else 0:=sphere_row_dot o i j
  have h : dot (Tilt.dir Y n x) (Tilt.dir X t x)-dot (Tilt.dir X n x) (Tilt.dir Y t x)= -1 := by
    rw [h0.1,h0.2,h1.1,h1.2]
    change dotProduct _ _-dotProduct _ _=_
    simp [←show B=coneFrame T p from rfl,add_dotProduct,dotProduct_sub,dotProduct_add,
      smul_dotProduct,dotProduct_smul,neg_dotProduct,dotProduct_neg,ij]
  rw [eqX,eqY];linarith

end
end Ericksen.Plane.Dilation
