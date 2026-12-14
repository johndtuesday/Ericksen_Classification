import Ericksen.AffinePressureSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Euclidean distance from the material dilation center. -/
def coneRadius (p x : V) := Real.sqrt (dot (x-p) (x-p))

/-- Outward radial unit vector, with the center excluded in its differential laws. -/
def coneUnit (p x : V) := unitDirection (x-p)

/-- The physical squared-radius reading using the actual radial direction. -/
def coneReading (T : V → Mat) (p x : V) := dot (coneUnit p x) ((T x).mulVec (coneUnit p x))

/-- The true angular gradient of the radial reading for a homogeneous pullback. -/
def coneGradient (T : V → Mat) (p x : V) :=
  (2:ℝ) • ((T x).mulVec (coneUnit p x)-coneReading T p x • coneUnit p x)

/-- Angular gradient length as a Cartesian scalar in a neighborhood. -/
def coneSpeed (T : V → Mat) (p x : V) := Real.sqrt (dot (coneGradient T p x) (coneGradient T p x))

/-- Canonical gradient-adapted sphere frame. Its third row fixes the orientation. -/
def coneFrame (T : V → Mat) (p x : V) : Mat :=
  let e:=coneUnit p x
  let n:=unitDirection (coneGradient T p x)
  ![e,n,crossProduct e n]

/-- Physical vector field corresponding to a unit angular step, at variable radius. -/
def sphereField (T : V → Mat) (p : V) (i : Fin 2) (x : V) := coneRadius p x • coneFrame T p x i.succ

/-- Euclidean rows of an orthogonal matrix have their prescribed mutual dot products. -/
theorem sphere_row_dot {E : Mat} (ort : E.transpose*E=1) (i j : Fin 3) :
    dot (E i) (E j)=if i=j then 1 else 0 := by
  simpa [dot,Matrix.mul_apply,Matrix.one_apply] using congrArg (fun m : Mat=>m i j) (mul_eq_one_comm.mp ort)

/-- The actual Euclidean radius and direction agree with any positive radial parametrization. -/
theorem cone_radius_ray (p : V) {r : ℝ} (hr : 0<r) (E : Mat) (ort : E.transpose*E=1) :
    coneRadius p (p+r • E 0)=r ∧ coneUnit p (p+r • E 0)=E 0 := by
  have h:=unit_radial_multiple (v:=E 0) (by simpa using sphere_row_dot ort 0 0) hr
  simp [coneRadius,coneUnit,h,Real.sqrt_sq hr.le]

/-- Polar reconstruction at any point different from the center. -/
theorem cone_radius_reconstruct (p x : V) (hr : 0<coneRadius p x) :
    x=p+coneRadius p x • coneUnit p x ∧ dot (coneUnit p x) (coneUnit p x)=1 := by
  let v:=x-p
  let r:=coneRadius p x
  have sq : r^2=dot v v:=Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
  change x=p+r • (r⁻¹ • v) ∧ dotProduct (r⁻¹ • v) (r⁻¹ • v)=1
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,smul_dotProduct,dotProduct_smul]
  change x=p+(x-p) ∧ r⁻¹*(r⁻¹*dot v v)=1
  rw [←sq];constructor <;> first | abel | (field_simp [show r≠0 from hr.ne'] <;> ring)

/-- On the positive-speed locus the physical frame is orthogonal, has the
outward radial row and reads the actual angular gradient as (v,0). -/
theorem cone_frame_orthogonal (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) :
    let B:=coneFrame T p x
    B.transpose*B=1 ∧ x=p+coneRadius p x • B 0 ∧
    coneGradient T p x=coneSpeed T p x • B 1 := by
  intro B
  let e:=coneUnit p x
  let w:=coneGradient T p x
  let v:=coneSpeed T p x
  let n:=unitDirection w
  have he : dotProduct e e=1 := (cone_radius_reconstruct p x hr).2
  have h0 : dotProduct e w=0:=by
    change dotProduct e ((2:ℝ) • ((T x).mulVec e-dotProduct e ((T x).mulVec e) • e))=0
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,he];simp
  have s : v^2=dotProduct w w:=Real.sq_sqrt (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
  have hn : dotProduct n n=1 := by
    change dotProduct (v⁻¹ • w) (v⁻¹ • w)=1
    rw [smul_dotProduct,dotProduct_smul];change v⁻¹*(v⁻¹*dotProduct w w)=1
    rw [←s];field_simp [show v≠0 from hv.ne'] <;> ring
  have en : dotProduct e n=0:=by change dotProduct e (v⁻¹ • w)=0;rw [dotProduct_smul,h0];simp
  let t:=crossProduct e n
  have et : dotProduct e t=0:=dot_self_cross .. 
  have nt : dotProduct n t=0:=dot_cross_self ..
  have tt : dotProduct t t=1:=by simp [t,cross_dot_cross,he,hn,en]
  have orr : B*B.transpose=1:=by
    ext i j;change dotProduct ((![e,n,t] : Mat) i) ((![e,n,t] : Mat) j)=(1:Mat) i j
    fin_cases i <;> fin_cases j <;> simp [he,hn,tt,en,et,nt,dotProduct_comm t e,dotProduct_comm n e,dotProduct_comm t n,Matrix.one_apply]
  refine ⟨mul_eq_one_comm.mp orr,(cone_radius_reconstruct p x hr).1,?_⟩
  change w=v • (v⁻¹ • w);rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]

/-- The components of the physical angular gradient in any radial ruler
are exactly the two mixed Gram readings. -/
theorem cone_gradient_readings (T : V → Mat) (p : V) {r : ℝ} (hr : 0<r) (E : Mat) (ort : E.transpose*E=1) :
    let x:=p+r • E 0
    let G:=sphereGram T p r E
    coneReading T p x=G 0 0 ∧ (∀ i,dot (coneGradient T p x) (E (Fin.succ i))=angularCovector G i) ∧
      (coneSpeed T p x)^2=gradientSquare G := by
  intro x G
  have eu : coneUnit p x=E 0:=(cone_radius_ray p hr E ort).2
  let a:=(T x).mulVec (E 0)
  have read (i : Fin 3) : G i 0=dotProduct (E i) a:=by
    rw [show G i 0=_ from conjugate_reading (T x) E i 0]
    simp [a,readTensor,dotProduct,mulVec,Finset.mul_sum];congr 1;ext l;congr 1;ext j;ring
  have val : coneReading T p x=G 0 0:=by rw [coneReading,eu,read];rfl
  have comp (i : Fin 3) : dotProduct (E i) (coneGradient T p x)=2*(G i 0-G 0 0*(if i=0 then 1 else 0)) := by
    unfold coneGradient;rw [val,eu,dotProduct_smul,dotProduct_sub,dotProduct_smul,←read]
    exact congrArg (fun z : ℝ=>2*(G i 0-G 0 0*z)) (sphere_row_dot ort i 0)
  refine ⟨val,fun i=>by rw [show dot (coneGradient T p x) (E i.succ)=_ from dotProduct_comm ..,comp];simp [angularCovector],?_⟩
  let w:=coneGradient T p x
  have sq : Real.sqrt (dotProduct w w)^2=dotProduct w w := Real.sq_sqrt (Finset.sum_nonneg (s:=Finset.univ) fun (i : Fin 3) _=>mul_self_nonneg (w i))
  have norm : dotProduct (E.mulVec w) (E.mulVec w)=dotProduct w w:=by
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,ort,one_mulVec]
  change (Real.sqrt (dotProduct w w))^2=_
  rw [sq,←norm]
  change (∑ i : Fin 3,(dotProduct (E i) w)*(dotProduct (E i) w))=_
  simp [Fin.sum_univ_three,w,comp,gradientSquare,Fin.sum_univ_two,angularCovector];ring

end
end Ericksen.Plane.Dilation
