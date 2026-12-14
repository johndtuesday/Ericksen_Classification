import Ericksen.MarkedSpherePressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Gram at a regular sphere point in a specified Cartesian frame. -/
def sphereGram (T : V → Mat) (p : V) (r : ℝ) (E : Mat) := BlockStress.conjugate E (T (p+r • E 0))

/-- A smooth Cartesian extension of the radius reading, at fixed physical radius. -/
def radialValue (T : V → Mat) (p : V) (r : ℝ) (x : V) : ℝ :=
  let n:=r⁻¹ • (x-p)
  dot n ((T x).mulVec n)

/-- A Cartesian extension of the squared angular gradient. Its values on the
sphere agree with both squared angular components in every orthogonal ruler. -/
def angularSquareField (T : V → Mat) (p : V) (r : ℝ) (x : V) :=
  let n:=r⁻¹ • (x-p)
  let v:=(T x).mulVec n
  4*(dot v v-(radialValue T p r x)^2)

/-- The exact inverse-pressure gauge as a Cartesian scalar on the sphere with
constant trace L. This formula is independent of the choice of tangent frame. -/
def gaugeField (T : V → Mat) (p : V) (r L : ℝ) (x : V) :=
  -L*radialValue T p r x/2-(radialValue T p r x)^2/4-angularSquareField T p r x/4

private theorem read_dot (T : Mat) (u v : V) : readTensor T u v=dotProduct u (T.mulVec v) := by
  simp only [readTensor,dotProduct,Matrix.mulVec,Finset.mul_sum];congr 1;ext i;congr 1;ext j;ring

/-- The normal reading and angular gradient length on a physical sphere coincide
with their frame-independent smooth Cartesian extensions. -/
theorem sphere_scalar_values (T : V → Mat) (p : V) (r : ℝ) (nr : r≠0) (E : Mat) (ort : E.transpose*E=1) :
    let x:=p+r • E 0
    let G:=sphereGram T p r E
    radialValue T p r x=G 0 0 ∧ angularSquareField T p r x=gradientSquare G := by
  intro x G
  have n : r⁻¹ • (x-p)=E 0 := by simp [x,smul_smul,nr]
  let v:=(T x).mulVec (E 0)
  have en (i : Fin 3) : G i 0=E.mulVec v i := (conjugate_reading _ _ _ _).trans (read_dot ..)
  have rad : radialValue T p r x=G 0 0 := by rw [radialValue,n,en];rfl
  have norm : dotProduct (E.mulVec v) (E.mulVec v)=dotProduct v v := by
    rw [dotProduct_comm (E.mulVec v),dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,ort,one_mulVec]
  refine ⟨rad,?_⟩
  rw [angularSquareField,n,rad];change 4*(dotProduct v v-(G 0 0)^2)=_
  rw [←norm];simp [gradientSquare,angularCovector,Fin.sum_univ_two,en,dotProduct,Fin.sum_univ_three];ring

/-- The inverse angular pressure gauge also descends to the physical sphere. -/
theorem sphere_gauge_value (T : V → Mat) (p : V) (r L : ℝ) (nr : r≠0) (E : Mat)
    (ort : E.transpose*E=1) (sy : (T (p+r • E 0)).transpose=T (p+r • E 0))
    (det : (T (p+r • E 0)).det=1) (tr : (T (p+r • E 0)).trace=L)
    (nu : sphereGram T p r E 0 0≠0) : gaugeField T p r L (p+r • E 0)=inverseGauge L (sphereGram T p r E) := by
  let G:=sphereGram T p r E
  have d:=orthogonal_gram_data sy det ort
  have trace : G.trace=L := (OrbitPair.trace_orthogonal _ _ ort).trans tr
  have h:= (shape_inverse_trace G d.1 d.2 nu).2
  have vals:=sphere_scalar_values T p r nr E ort
  rw [gaugeField,vals.1,vals.2];change _=inverseGauge L G
  rw [inverseGauge,h,trace];field_simp [show G 0 0≠0 from nu];ring

/-- Smoothness of the frame-independent scalar extensions at a fixed radius. -/
theorem sphere_scalars_smooth (T : V → Mat) (p : V) (r L : ℝ) (x : V)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    ContDiffAt ℝ 2 (radialValue T p r) x ∧ ContDiffAt ℝ 2 (angularSquareField T p r) x ∧
    ContDiffAt ℝ 2 (gaugeField T p r L) x := by
  let n:=fun y : V=>r⁻¹ • (y-p)
  let v:=fun y=>(T y).mulVec (n y)
  have dn : ContDiffAt ℝ 2 n x := (contDiffAt_id.sub contDiffAt_const).const_smul _
  have dv (i) : ContDiffAt ℝ 2 (fun y=>v y i) x := ContDiffAt.sum (s:=Finset.univ) fun j _=>(reg i j).mul (contDiffAt_pi.mp dn j)
  have du : ContDiffAt ℝ 2 (radialValue T p r) x := ContDiffAt.sum (s:=Finset.univ) fun i _=>(contDiffAt_pi.mp dn i).mul (dv i)
  have ds : ContDiffAt ℝ 2 (angularSquareField T p r) x := contDiffAt_const.mul
    ((ContDiffAt.sum (fun i _=>(dv i).mul (dv i))).sub (du.pow 2))
  exact ⟨du,ds,(((contDiffAt_const.mul du).div_const 2).sub ((du.pow 2).div_const 4)).sub (ds.div_const 4)⟩

/-- Half of N times H acting on its angular gradient, in one physical frame. -/
def angularMetricWork (G : Mat) (a : Fin 2) :=
  (G 0 0/2)*(angularShape G).mulVec (angularCovector G) a

/-- Equation (A), evaluated on the two oriented orthonormal angular rows. The
exterior derivative is the difference of actual great-circle derivatives of
parallel-frame components. X is the spherical divergence of NH. -/
def angularExteriorIdentity (T : V → Mat) (p : V) (r : ℝ) (E : Mat) : Prop :=
  let g:=circleGram T p r E
  let G:=sphereGram T p r E
  let u:=G 0 0
  let w:=angularCovector G
  let X:=blockDivergence weightedShape T p r E
  let ds:=fun i=>deriv (fun t=>gradientSquare (g i t)) 0
  deriv (fun t=>angularMetricWork (g 0 t) 1) 0-deriv (fun t=>angularMetricWork (g 1 t) 0) 0-
    (w 0*X 1-w 1*X 0)-(w 0*ds 1-w 1*ds 0)/(4*u)=0

end
end Ericksen.Plane.Dilation
