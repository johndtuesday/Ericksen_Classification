import Ericksen.RankOneSphereConnection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The direction of the proposed rotation axis for the level circles of u. -/
def sphereAxisLine (T : V → Mat) (p x : V) : V :=
  coneFrame T p x 1-sphereConnection T p 1 x • coneUnit p x

/-- The axis vector has component one along the gradient direction and
generates the transverse tangent by crossing with the radial unit. -/
theorem sphere_axis_transverse (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) :
    let B:=coneFrame T p x
    dot (sphereAxisLine T p x) (B 1)=1 ∧ crossProduct (B 0) (sphereAxisLine T p x)=B 2 := by
  intro B
  have ort: B.transpose*B=1:=(cone_frame_orthogonal T p x hr hv).1
  change dotProduct (B 1-_ • B 0) (B 1)=1 ∧ crossProduct (B 0) (B 1-_ • B 0)=B 2
  constructor
  · rw [sub_dotProduct,smul_dotProduct]
    rw [show dotProduct (B 1) (B 1)=1 by simpa using sphere_row_dot ort 1 1,
      show dotProduct (B 0) (B 1)=0 by simpa using sphere_row_dot ort 0 1];simp
  · simp [map_sub];rfl

/-- With the rank-one connection laws the axis line has zero transverse
derivative and its longitudinal derivative is a scalar multiple of itself. -/
theorem sphere_axis_line_jets (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x)
    (alpha : sphereConnection T p 0 x=0)
    (xb : along (sphereField T p 0) (sphereConnection T p 1) x= -1-(sphereConnection T p 1 x)^2)
    (yb : along (sphereField T p 1) (sphereConnection T p 1) x=0) :
    let W:=sphereAxisLine T p;let β:=sphereConnection T p 1
    DifferentiableAt ℝ W x ∧ Tilt.dir (sphereField T p 0) W x= -(β x) • W x ∧
      Tilt.dir (sphereField T p 1) W x=0 := by
  intro W β
  let B:=coneFrame T p x;let e:=coneUnit p;let n:=fun y=>coneFrame T p y 1
  have R:=cone_frame_regular T p x hr hv reg
  have de:=(cone_radial_regular p x hr).2.differentiableAt (by decide)
  have dn:=(R.2.2.2 1).differentiableAt (by decide)
  have db:=(sphere_connection_regular T p x hr hv reg 1).2
  refine ⟨dn.sub (db.smul de),?_⟩
  have jet (i : Fin 2) :
      Tilt.dir (sphereField T p i) W x =
        ((if i=0 then -(B 0) else 0)+sphereConnection T p i x • B 2)-
          (β x • B i.succ+along (sphereField T p i) β x • B 0) := by
    change fderiv ℝ (fun y=>n y-β y • e y) x _=_
    rw [fderiv_sub dn (db.smul de)]
    change Tilt.dir (sphereField T p i) n x-Tilt.dir (sphereField T p i) (fun y=>β y • e y) x=_
    rw [Tilt.dir_smul _ e β db de]
    exact congrArg₂ (·-·) (sphere_connection_rows T p x hr hv reg i).1
      (congrArg (fun z : V=>β x • z+along (sphereField T p i) β x • B 0) (sphere_radial_derivatives T p x hr hv i).2)
  constructor
  · rw [jet 0,alpha,show along (sphereField T p 0) β x=_ from xb]
    change (if (0:Fin 2)=0 then -(B 0) else 0)+0 • B 2-
      (β x • B 1+(-1-β x^2) • B 0)= -(β x) • (B 1-β x • B 0)
    ext j;simp [Pi.smul_apply,smul_eq_mul];ring
  · rw [jet 1,show along (sphereField T p 1) β x=0 from yb]
    change (if (1:Fin 2)=0 then -(B 0) else 0)+β x • B 2-(β x • B 2+0 • B 0)=0
    simp

end
end Ericksen.Plane.Dilation
