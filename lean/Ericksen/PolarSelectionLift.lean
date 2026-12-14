import Ericksen.ExhaustingBracketBalls

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Unwrapped angular label on the half-space facing longitude t. The radius is
computed in the rotated ruler. The additive real t preserves the chosen winding. -/
def polarBallLabel (t : ℝ) (x : V) : V :=
  let a:=x 0*Real.cos t+x 1*Real.sin t
  let b:=-x 0*Real.sin t+x 1*Real.cos t
  let δ:=Real.arctan (b/a)
  ![Real.log (a/Real.cos δ),t+δ,x 2]

/-- On the facing half-space the logarithmic lift is continuous and is an exact
right inverse of physical cylindrical position. -/
theorem polar_ball_label_regular (t : ℝ) (x : V) (pos : 0<x 0*Real.cos t+x 1*Real.sin t) :
    ContinuousAt (polarBallLabel t) x ∧ tubeLogPosition (polarBallLabel t x)=x := by
  let A:=fun x : V=>x 0*Real.cos t+x 1*Real.sin t
  let B:=fun x : V=> -x 0*Real.sin t+x 1*Real.cos t
  let δ:=fun x=>Real.arctan (B x/A x)
  have cA : Continuous A:=by dsimp [A];fun_prop
  have cB : Continuous B:=by dsimp [B];fun_prop
  have cδ : ContinuousAt δ x:=Real.continuous_arctan.continuousAt.comp (cB.continuousAt.div cA.continuousAt pos.ne')
  have pc : 0<Real.cos (δ x):=Real.cos_arctan_pos _
  have rad : 0<A x/Real.cos (δ x):=div_pos pos pc
  have R : A x/Real.cos (δ x)*Real.cos (δ x)=A x:=div_mul_cancel₀ _ pc.ne'
  have T : A x/Real.cos (δ x)*Real.sin (δ x)=B x:=by
    rw [div_mul_eq_mul_div, mul_div_assoc,←Real.tan_eq_sin_div_cos,Real.tan_arctan]
    field_simp [show A x≠0 from pos.ne']
  constructor
  · apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact (cA.continuousAt.div (Real.continuous_cos.continuousAt.comp cδ) pc.ne').log rad.ne'
    · exact continuousAt_const.add cδ
    · exact (continuous_apply 2).continuousAt
  · ext i;fin_cases i
    · change Real.exp (Real.log (A x/Real.cos (δ x)))*Real.cos (t+δ x)=x 0
      rw [Real.exp_log rad,Real.cos_add,mul_sub]
      calc
        _ = (A x)*Real.cos t-(B x)*Real.sin t:=by linear_combination Real.cos t*R-Real.sin t*T
        _ = x 0:=by dsimp [A,B];nlinarith [congrArg (fun z : ℝ=>x 0*z) (Real.sin_sq_add_cos_sq t)]
    · change Real.exp (Real.log (A x/Real.cos (δ x)))*Real.sin (t+δ x)=x 1
      rw [Real.exp_log rad,Real.sin_add,mul_add]
      calc
        _ = (A x)*Real.sin t+(B x)*Real.cos t:=by linear_combination Real.sin t*R+Real.cos t*T
        _ = x 1:=by dsimp [A,B];nlinarith [congrArg (fun z : ℝ=>x 1*z) (Real.sin_sq_add_cos_sq t)]
    · rfl

/-- A physical ball of radius u/4 centered at cylindrical radius u stays in the
facing half-space. This also holds in the Cartesian product norm used by the project. -/
theorem polar_quarter_ball_facing (u t h : ℝ) (pu : 0<u) {x : V}
    (hx : x∈closedBall (cyl u t h) (u/4)) : 0<x 0*Real.cos t+x 1*Real.sin t := by
  have bound (j : Fin 3) : |x j-(cyl u t h) j|≤u/4:=by
    calc
      _ ≤ dist x (cyl u t h):=by simpa [Real.dist_eq] using dist_le_pi_dist x (cyl u t h) j
      _ ≤ _:=hx
  have a:=abs_mul (x 0-u*Real.cos t) (Real.cos t)
  have b:=abs_mul (x 1-u*Real.sin t) (Real.sin t)
  have p0 : |(x 0-u*Real.cos t)*Real.cos t|≤u/4:=a.le.trans ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (bound 0))
  have p1 : |(x 1-u*Real.sin t)*Real.sin t|≤u/4:=b.le.trans ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (bound 1))
  nlinarith [(abs_le.mp p0).1,(abs_le.mp p1).1,congrArg (fun z : ℝ=>u*z) (Real.sin_sq_add_cos_sq t)]

/-- The quarter-ball lift takes its center to the specified logarithmic radius and
real angle. Every point in that closed ball has a continuous local inverse at its mark. -/
theorem polar_quarter_ball_lift (u t h : ℝ) (pu : 0<u) :
    polarBallLabel t (cyl u t h)=![Real.log u,t,h] ∧
      ∀ x∈closedBall (cyl u t h) (u/4),ContinuousAt (polarBallLabel t) x ∧ tubeLogPosition (polarBallLabel t x)=x := by
  have a : u*Real.cos t*Real.cos t+u*Real.sin t*Real.sin t=u:=by nlinarith [congrArg (fun z : ℝ=>u*z) (Real.sin_sq_add_cos_sq t)]
  have b : -(u*Real.cos t)*Real.sin t+u*Real.sin t*Real.cos t=0:=by ring
  refine ⟨?_,fun x hx=>polar_ball_label_regular t x (polar_quarter_ball_facing u t h pu hx)⟩
  simp [polarBallLabel,cyl,a,show -(u*Real.cos t*Real.sin t)+u*Real.sin t*Real.cos t=0 by ring]

end
end Ericksen.Plane.Dilation
