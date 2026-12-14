import Ericksen.WorkProjectiveClosure
namespace Ericksen.OneTwist
open Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The bilinear part of (S3) and (S4), with the two factors kept separate
to differentiate the vector field along an actual solution. -/
def workQuadraticForm (q : ℝ) (r : Fin 2) (x y : Vec 6 × V) : Vec 6 × V :=
  let u:=x.1
  let w:=y.1
  let v:=y.2
  let j:=1-q
  let k:=q/j
  if r=0 then
    (![k*u 4*w 5,-q*u 2*w 3,-u 4*w 3+u 4*w 5/j,u 1*w 2,
       j*u 2*w 3-u 2*w 5,u 0*w 4],![-u 2*v 1-u 4*v 2,u 0*v 0,u 1*v 0])
  else
    (![-u 1*w 5-k*u 4*w 5,u 0*w 3,-u 4*w 5/j,-u 0*w 1/q,
       u 2*w 5,-u 0*(w 1+k*w 4)/k],![u 2*v 1,-u 0*v 0-u 5*v 2,u 3*v 1])

/-- Only the active speed coordinate carries the linear dilation term. -/
def workRatePart (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) : Vec 6 × V :=
  (0,if r=0 then ![-γ*x.2 0,0,0] else ![0,-γ*x.2 1,0])

/-- The split into a bilinear diagonal and a linear rate term gives
exactly the archived work and speed field. -/
theorem work_lift_quadratic_split (d : V) (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) :
    workLiftField d γ r x=workQuadraticForm (netWorkLambda d) r x x+workRatePart γ r x := by
  apply Prod.ext
  · fin_cases r <;> simp [workLiftField,workOrbitField,netFirstWorkField,netSecondWorkField,workQuadraticForm,workRatePart]
  · ext i
    fin_cases r <;> fin_cases i <;>
      simp [workLiftField,workLiftMatrix,mulVec,dotProduct,Fin.sum_univ_three,workQuadraticForm,workRatePart] <;> ring

set_option maxHeartbeats 1500000 in
/-- The polarized work and speed readings form a continuous bilinear map. -/
def workQuadraticCLM (q : ℝ) (r : Fin 2) :
    (Vec 6 × V) →L[ℝ] (Vec 6 × V) →L[ℝ] (Vec 6 × V) := by
  let B : (Vec 6 × V) →ₗ[ℝ] (Vec 6 × V) →ₗ[ℝ] (Vec 6 × V) :=
    LinearMap.mk₂ ℝ (workQuadraticForm q r) (by
      intro x y z
      apply Prod.ext <;> ext i <;> fin_cases r <;> fin_cases i <;> simp [workQuadraticForm] <;> ring) (by
      intro c x y
      apply Prod.ext <;> ext i <;> fin_cases r <;> fin_cases i <;> simp [workQuadraticForm] <;> ring) (by
      intro x y z
      apply Prod.ext <;> ext i <;> fin_cases r <;> fin_cases i <;> simp [workQuadraticForm] <;> ring) (by
      intro c x y
      apply Prod.ext <;> ext i <;> fin_cases r <;> fin_cases i <;> simp [workQuadraticForm] <;> ring)
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

/-- Evaluating the continuous bilinear map recovers the explicit rows. -/
theorem work_quadratic_clm_apply (q : ℝ) (r : Fin 2) (x y : Vec 6 × V) :
    workQuadraticCLM q r x y=workQuadraticForm q r x y := rfl

/-- The dilation part is a continuous linear map for either clock. -/
def workRateCLM (γ : ℝ) (r : Fin 2) : (Vec 6 × V) →L[ℝ] (Vec 6 × V) :=
  LinearMap.toContinuousLinearMap {
    toFun := workRatePart γ r
    map_add' := by intro x y;apply Prod.ext (by simp [workRatePart]);ext i;fin_cases r <;> fin_cases i <;> simp [workRatePart,mul_add]
    map_smul' := by intro c x;apply Prod.ext (by simp [workRatePart]);ext i;fin_cases r <;> fin_cases i <;> simp [workRatePart] <;> ring }

/-- Evaluation of the linear rate operator is its active diagonal reading. -/
theorem work_rate_clm_apply (γ : ℝ) (r : Fin 2) (x : Vec 6 × V) :
    workRateCLM γ r x=workRatePart γ r x := rfl
end
end Ericksen.OneTwist
