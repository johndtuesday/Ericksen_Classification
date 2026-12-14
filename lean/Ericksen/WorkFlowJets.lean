import Ericksen.WorkQuadraticForm
import Ericksen.CubicBoundaryContact
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The velocity of a work and speed state in polarized notation. -/
def workJetVelocity (q γ : ℝ) (r : Fin 2) (x : Vec 6 × V) :=
  workQuadraticForm q r x x+workRatePart γ r x

/-- The differential of the lifted field on a tangent vector. -/
def workJetTangent (q γ : ℝ) (r : Fin 2) (x h : Vec 6 × V) :=
  workQuadraticForm q r x h+workQuadraticForm q r h x+workRatePart γ r h

/-- The second time derivative along the work and speed system. -/
def workJetAcceleration (q γ : ℝ) (r : Fin 2) (x : Vec 6 × V) :=
  workJetTangent q γ r x (workJetVelocity q γ r x)

/-- The third time derivative includes the two differentiated velocity
factors in addition to the field differential on acceleration. -/
def workJetThird (q γ : ℝ) (r : Fin 2) (x : Vec 6 × V) :=
  let v:=workJetVelocity q γ r x
  workJetTangent q γ r x (workJetAcceleration q γ r x)+(workQuadraticForm q r v v+workQuadraticForm q r v v)

/-- Ordinary product-rule differentiation of the polarized field. -/
theorem work_form_along {x y : ℝ → Vec 6 × V} {u v : Vec 6 × V} {t : ℝ}
    (q : ℝ) (r : Fin 2) (dx : HasDerivAt x u t) (dy : HasDerivAt y v t) :
    HasDerivAt (fun s=>workQuadraticForm q r (x s) (y s))
      (workQuadraticForm q r (x t) v+workQuadraticForm q r u (y t)) t :=
  (workQuadraticCLM q r).hasDerivAt_of_bilinear dx dy

/-- Differentiation of the active dilation term. -/
theorem work_rate_along {x : ℝ → Vec 6 × V} {u : Vec 6 × V} {t : ℝ}
    (γ : ℝ) (r : Fin 2) (dx : HasDerivAt x u t) :
    HasDerivAt (fun s=>workRatePart γ r (x s)) (workRatePart γ r u) t :=
  (workRateCLM γ r).hasFDerivAt.comp_hasDerivAt _ dx

/-- The first three derivative readings of any actual lifted trajectory,
obtained by differentiating the same two polynomial rows at every time. -/
theorem work_solution_three_jets {q γ : ℝ} {r : Fin 2} (x : ℝ → Vec 6 × V)
    (eq : ∀ t,HasDerivAt x (workJetVelocity q γ r (x t)) t) (t : ℝ) :
    HasDerivAt (fun s=>workJetVelocity q γ r (x s)) (workJetAcceleration q γ r (x t)) t ∧
    HasDerivAt (fun s=>workJetAcceleration q γ r (x s)) (workJetThird q γ r (x t)) t := by
  have dv (s) := (work_form_along q r (eq s) (eq s)).add (work_rate_along γ r (eq s))
  refine ⟨dv t,?_⟩
  have v : HasDerivAt (fun s=>workJetVelocity q γ r (x s)) (workJetAcceleration q γ r (x t)) t := dv t
  have der := ((work_form_along q r (eq t) v).add (work_form_along q r v (eq t))).add (work_rate_along γ r v)
  apply der.congr_deriv
  dsimp only [workJetThird,workJetTangent]
  abel

/-- The iterated derivatives of each actual speed coordinate at zero
are precisely the velocity, acceleration, and cubic rows at its state. -/
theorem work_axis_speed_jets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (z : Vec 6 × V) (i : Fin 3) :
    let v:=fun t=>(workLiftFlow pos inj γ r (t,z)).2 i
    let q:=netWorkLambda d
    deriv v 0=(workJetVelocity q γ r z).2 i ∧
      iteratedDeriv 2 v 0=(workJetAcceleration q γ r z).2 i ∧
      iteratedDeriv 3 v 0=(workJetThird q γ r z).2 i := by
  let x:=fun t=>workLiftFlow pos inj γ r (t,z)
  let q:=netWorkLambda d
  let pr : (Vec 6 × V) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have eq (t) : HasDerivAt x (workJetVelocity q γ r (x t)) t := by
    rw [show workJetVelocity q γ r (x t)=_ from (work_lift_quadratic_split d γ r (x t)).symm]
    exact work_lift_flow_derivative pos inj γ r z t
  have e0 : x 0=z:=work_lift_flow_zero pos inj γ r z
  have d0 : deriv (fun s=>pr (x s))=fun s=>pr (workJetVelocity q γ r (x s)) :=
    funext fun s=>(pr.hasFDerivAt.comp_hasDerivAt s (eq s)).deriv
  have d1 : deriv (fun s=>pr (workJetVelocity q γ r (x s)))=fun s=>pr (workJetAcceleration q γ r (x s)) :=
    funext fun s=>(pr.hasFDerivAt.comp_hasDerivAt s (work_solution_three_jets x eq s).1).deriv
  have d2 := (pr.hasFDerivAt.comp_hasDerivAt 0 (work_solution_three_jets x eq 0).2).deriv
  change deriv (fun s=>pr (x s)) 0=_ ∧ iteratedDeriv 2 (fun s=>pr (x s)) 0=_ ∧ iteratedDeriv 3 (fun s=>pr (x s)) 0=_
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d0,d1] at *
  exact ⟨congrArg (fun y=>pr (workJetVelocity q γ r y)) e0,
    congrArg (fun y=>pr (workJetAcceleration q γ r y)) e0,d2.trans (congrArg (fun y=>pr (workJetThird q γ r y)) e0)⟩

/-- At a componentwise nonnegative initial ray, a vanishing speed has
zero velocity. If its acceleration is also zero, its cubic row vanishes. -/
theorem work_axis_contact_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (γ : ℝ) (r : Fin 2) (z : Vec 6 × V) (i : Fin 3) (zero : z.2 i=0)
    (nonneg : ∀ᶠ t in 𝓝 0,0≤(workLiftFlow pos inj γ r (t,z)).2 i) :
    (workJetVelocity (netWorkLambda d) γ r z).2 i=0 ∧
    ((workJetAcceleration (netWorkLambda d) γ r z).2 i=0 → (workJetThird (netWorkLambda d) γ r z).2 i=0) := by
  let v:=fun t=>(workLiftFlow pos inj γ r (t,z)).2 i
  have reg : ContDiff ℝ 3 v := contDiff_iff_contDiffAt.mpr fun t=>
    (analyticAt_pi_iff.mp (analyticAt_snd.comp ((work_lift_flow_analytic pos inj γ r (t,z)).comp (f:=fun s : ℝ=>(s,z))
      (analyticAt_id.prod analyticAt_const))) i).contDiffAt
  have base : v 0=0 := by simp [v,work_lift_flow_zero,zero]
  have minv : IsLocalMin v 0 := by simpa only [IsLocalMin,IsMinFilter,base] using nonneg
  have first:=minv.deriv_eq_zero
  obtain ⟨hv,ha,hj⟩:=work_axis_speed_jets pos inj γ r z i
  exact ⟨hv.symm.trans first,fun a=>hj.symm.trans (cubic_boundary_contact reg nonneg base first (ha.trans a))⟩
end
end Ericksen.OneTwist
