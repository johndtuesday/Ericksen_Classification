import Ericksen.ParallelShapeVariation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The two scalar rows of (B), using the signed shape coefficient and the
explicit partial derivatives of the reconstructed coefficients. P and Q are
the respective Laplacian values at u, after subtracting the radial terms. -/
def sphericalSystemB (L K u s M P Q a b : ℝ) : Prop :=
  let D:=transverseShape L K u s
  let A:=longitudinalShape L K u s
  let mU:=shearU L u s A M D
  let mS:=shearS L K u s A M D
  2*s*transverseS L K u s*a-2*s*mS*b=
    -Q/u-P*D-s*transverseU L u s+s*D/(2*u) ∧
  (2*u*M-u*s*mS)*a+(-u*s*(longitudinalS L K u s+2*transverseS L K u s)-u*(A-D)-s/(2*u))*b=
    (s*M+u*s*mU+3*u*P*M)/2

/-- Directional derivative of the length of the true angular radius gradient
in a physical parallel frame. These are a and b in the manuscript. -/
def gradientSpeedRate (g : ℝ → Mat) := deriv (fun t=>Real.sqrt (gradientSquare (g t))) 0

/-- In a gradient-aligned frame the rate of the gradient norm is the first
component of the spherical Hessian, including for the transverse ray. -/
theorem gradient_speed_derivative (g : ℝ → Mat) {v a b : ℝ} (pos : 0<v)
    (x : angularCovector (g 0) 0=v) (y : angularCovector (g 0) 1=0)
    (dx : HasDerivAt (fun t=>angularCovector (g t) 0) a 0)
    (dy : HasDerivAt (fun t=>angularCovector (g t) 1) b 0) :
    HasDerivAt (fun t=>gradientSquare (g t)) (2*v*a) 0 ∧ gradientSpeedRate g=a := by
  have h:=(dx.pow 2).add (dy.pow 2)
  have eq (t : ℝ) : gradientSquare (g t)=angularCovector (g t) 0^2+angularCovector (g t) 1^2:=by simp [gradientSquare,Fin.sum_univ_two]
  have hs : HasDerivAt (fun t=>gradientSquare (g t)) (2*v*a) 0:= by
    simp_rw [eq];simpa [x,y] using h
  refine ⟨hs,?_⟩
  have val : gradientSquare (g 0)=v^2:=by simp [eq,x,y]
  have rd:=(Real.hasDerivAt_sqrt (val ▸ pow_ne_zero 2 pos.ne')).comp 0 hs
  change deriv (Real.sqrt ∘ fun t=>gradientSquare (g t)) 0=a
  rw [rd.deriv,val,Real.sqrt_sq pos.le]
  field_simp [pos.ne']

/-- Component elimination of the two pressure identities. The inputs are the
inverse radial flux and exterior equation evaluated on the actual parallel
jets in the two adapted directions. -/
theorem system_rows_of_parallel_rates (g : Fin 2 → ℝ → Mat)
    (L K u v M P U a b : ℝ) (nu : u≠0) (nv : v≠0) :
    let s:=v^2
    let A:=longitudinalShape L K u s
    let D:=transverseShape L K u s
    let au:=longitudinalU L u s
    let az:=longitudinalS L K u s
    let mu:=shearU L u s A M D
    let mz:=shearS L K u s A M D
    let dU:=transverseU L u s
    let dz:=transverseS L K u s
    parallelRates (g 0) u v A M D v a b (au*v+az*(2*v*a)) (mu*v+mz*(2*v*a)) (dU*v+dz*(2*v*a)) →
    parallelRates (g 1) u v A M D 0 b (P-a) (au*0+az*(2*v*b)) (mu*0+mz*(2*v*b)) (dU*0+dz*(2*v*b)) →
    6*(1/u+s*D/4)+2*(deriv (fun t=>(g 0 t).adjugate 0 1) 0+deriv (fun t=>(g 1 t).adjugate 0 2) 0)=U →
    deriv (fun t=>angularMetricWork (g 0 t) 1) 0-deriv (fun t=>angularMetricWork (g 1 t) 0) 0-
      v*(deriv (fun t=>weightedShape (g 0 t) 1 0) 0+deriv (fun t=>weightedShape (g 1 t) 1 1) 0)-
      (v*(2*v*b))/(4*u)=0 →
    sphericalSystemB L K u s M P (U-6/u) a b := by
  intro s A D au az mu mz dU dz n t flux curl
  rw [n.1,t.2.1] at flux
  rw [n.2.2.2.1,t.2.2.1,n.2.2.2.2.1,t.2.2.2.2.2] at curl
  change 2*s*dz*a-2*s*mz*b= -(U-6/u)/u-P*D-s*dU+s*D/(2*u) ∧
    (2*u*M-u*s*mz)*a+(-u*s*(az+2*dz)-u*(A-D)-s/(2*u))*b=(s*M+u*s*mu+3*u*P*M)/2
  dsimp only [s] at flux curl ⊢
  constructor
  · linear_combination (norm := (field_simp [nu,nv] <;> ring)) -(1/u)*flux
  · linear_combination (norm := (field_simp [nu,nv] <;> ring)) curl

end
end Ericksen.Plane.Dilation
