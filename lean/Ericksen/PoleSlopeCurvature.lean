import Ericksen.PoleSlopeJets
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- For a degree-zero tensor component, the second slope derivative carries
the square of the true reference radius. All three Cartesian second
readings are recovered, also when the marked radius differs from one. -/
theorem pole_degree_zero_slope_hessian {F : V → ℝ} {p : V} {ξ : ℝ} (nr : p 1≠0)
    (a : poleEulerAt F 0 (poleSlopePoint p ξ)) :
    let P:=poleSlopeProfile p 1 F
    let z:=poleSlopePoint p ξ
    (p 1)^2*pd 2 (pd 2 F) z=deriv (deriv P) ξ ∧
    (p 1)^2*pd 1 (pd 2 F) z= -ξ*deriv (deriv P) ξ-deriv P ξ ∧
    (p 1)^2*pd 1 (pd 1 F) z=ξ^2*deriv (deriv P) ξ+2*ξ*deriv P ξ := by
  intro P z
  let r:=p 1
  have lim:=((pole_slope_mark p nr).1 ξ).continuousAt.tendsto
  have first : deriv P =ᶠ[𝓝 ξ] poleSlopeProfile p r (pd 2 F) := by
    filter_upwards [lim.eventually a.1.eventually_analyticAt] with t at'
    simpa only [one_mul,P,r,poleSlopeProfile] using (pole_slope_jet (c:=1) at').2
  have j2:=first.deriv_eq.trans (pole_slope_jet (c:=r) (null_partial_analytic a.1 2)).2
  have j1 : deriv P ξ=r*pd 2 F z:=first.self_of_nhds
  have p1:=pole_euler_partial_weight a (k:=1) (by decide)
  have p2:=pole_euler_partial_weight a (k:=2) (by decide)
  have h:=a.2.self_of_nhds
  have hx:=p1.2.self_of_nhds
  have hz:=p2.2.self_of_nhds
  rw [pole_euler_partials] at h hx hz
  change r*pd 1 F z+(r*ξ)*pd 2 F z=0*F z at h
  change r*pd 1 (pd 1 F) z+(r*ξ)*pd 2 (pd 1 F) z=(0-1)*pd 1 F z at hx
  change r*pd 1 (pd 2 F) z+(r*ξ)*pd 2 (pd 2 F) z=(0-1)*pd 2 F z at hz
  rw [pd_commute a.1.contDiffAt 2 1] at hx
  change deriv (deriv P) ξ=r*r*pd 2 (pd 2 F) z at j2
  change r^2*_= _ ∧ r^2*_= _ ∧ r^2*_= _
  rw [j1,j2]
  refine ⟨by ring,?_,?_⟩
  · linear_combination r*hz
  · linear_combination r*hx-r*ξ*hz-h

/-- Linearized lowered sectional numerator for a Cartesian metric
variation with components P, R, and U on the actual moving chart. -/
def poleCartesianCurvature (P R U : V → ℝ) (z : V) :=
  -(pd 2 (pd 2 P) z-2*pd 1 (pd 2 R) z+pd 1 (pd 1 U) z)/2

/-- The unit-radius expression used by the homogeneous leaf obstruction
is the actual Cartesian curvature reading times the squared marked radius. -/
theorem pole_curvature_rescaling {P R U : V → ℝ} {p : V} {ξ : ℝ} (nr : p 1≠0)
    (ep : poleEulerAt P 0 (poleSlopePoint p ξ)) (er : poleEulerAt R 0 (poleSlopePoint p ξ))
    (eu : poleEulerAt U 0 (poleSlopePoint p ξ)) :
    properLeafCurvature (poleSlopeProfile p 1 P) (poleSlopeProfile p 1 R) (poleSlopeProfile p 1 U) ξ=
      (p 1)^2*poleCartesianCurvature P R U (poleSlopePoint p ξ) := by
  have jet (F : V → ℝ) (a : poleEulerAt F 0 (poleSlopePoint p ξ)) :=
    let af:=(pole_slope_jet (c:=1) a.1).1
    proper_degree_zero_hessian (af.eventually_analyticAt.mono fun _ b=>b.differentiableAt) af.deriv.differentiableAt
  unfold properLeafCurvature poleCartesianCurvature
  rw [(jet _ ep).1,(jet _ er).2.1,(jet _ eu).2.2]
  have jp:=(pole_degree_zero_slope_hessian nr ep).1
  have jr:=(pole_degree_zero_slope_hessian nr er).2.1
  have ju:=(pole_degree_zero_slope_hessian nr eu).2.2
  linear_combination jp/2-jr+ju/2
end
end Ericksen.OneTwist
