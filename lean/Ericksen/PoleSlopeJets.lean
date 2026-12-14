import Ericksen.PoleTensorWeights
import Ericksen.ProperLeafChart
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The slope section of the actual fixed-time leaf at the marked radius. -/
def poleSlopePoint (p : V) (ξ : ℝ) : V := ![p 0,p 1,p 1*ξ]

/-- The scaled restriction of a Cartesian reading to the slope section. -/
def poleSlopeProfile (p : V) (c : ℝ) (F : V → ℝ) (ξ : ℝ) := c*F (poleSlopePoint p ξ)

/-- The section is analytic and crosses the original mark at its true slope. -/
theorem pole_slope_mark (p : V) (nr : p 1≠0) :
    (∀ ξ,AnalyticAt ℝ (poleSlopePoint p) ξ) ∧ poleSlopePoint p (p 2/p 1)=p := by
  constructor
  · intro ξ;apply analyticAt_pi_iff.mpr;intro k;fin_cases k
    exact analyticAt_const
    exact analyticAt_const
    exact analyticAt_const.mul analyticAt_id
  · funext k;fin_cases k <;> simp [poleSlopePoint];field_simp [nr]

/-- The derivative of a normalized profile on the marked section reads
the Cartesian height derivative with both scale factors present. -/
theorem pole_slope_jet {F : V → ℝ} {p : V} {ξ c : ℝ}
    (a : AnalyticAt ℝ F (poleSlopePoint p ξ)) :
    AnalyticAt ℝ (poleSlopeProfile p c F) ξ ∧
      deriv (poleSlopeProfile p c F) ξ=c*p 1*pd 2 F (poleSlopePoint p ξ) := by
  have loc : AnalyticAt ℝ (poleSlopePoint p) ξ := by
    apply analyticAt_pi_iff.mpr;intro k;fin_cases k
    exact analyticAt_const
    exact analyticAt_const
    exact analyticAt_const.mul analyticAt_id
  refine ⟨analyticAt_const.mul (a.comp loc),?_⟩
  have dz:= (null_coordinate_slices a.differentiableAt).2
  have jet:= (dz.comp ξ ((hasDerivAt_id' ξ).const_mul (p 1))).const_mul c
  change deriv (fun x=>c*F ![p 0,p 1,p 1*x]) ξ=_
  exact jet.deriv.trans (by change c*(pd 2 F (poleSlopePoint p ξ)*(p 1*1))=_;ring)

/-- Euler's differential in terms of the two Cartesian partial derivatives. -/
theorem pole_euler_partials (F : V → ℝ) (z : V) :
    fderiv ℝ F z (![0,z 1,z 2] : V)=z 1*pd 1 F z+z 2*pd 2 F z :=
  pole_tangent_read 0 1 2 (by decide) (by decide) (by decide) _ _ _ rfl

/-- The analytic Euler equation persists as a germ at all nearby points. -/
theorem pole_euler_near {F : V → ℝ} {w : ℝ} {p : V} (a : poleEulerAt F w p) :
    ∀ᶠ y in 𝓝 p,poleEulerAt F w y := a.1.eventually_analyticAt.and (eventually_eventually_nhds.mpr a.2)

/-- Derivatives of a degree-one velocity profile reproduce both material
strain readings at the marked radius. -/
theorem pole_velocity_slope_jet {F : V → ℝ} {p : V} {ξ : ℝ} (nr : p 1≠0)
    (a : poleEulerAt F 1 (poleSlopePoint p ξ)) :
    let Vc:=poleSlopeProfile p (p 1)⁻¹ F
    let z:=poleSlopePoint p ξ
    AnalyticAt ℝ Vc ξ ∧ pd 1 F z=Vc ξ-ξ*deriv Vc ξ ∧ pd 2 F z=deriv Vc ξ := by
  intro Vc z
  have j:=pole_slope_jet (c:=(p 1)⁻¹) a.1
  have h:=a.2.self_of_nhds
  rw [pole_euler_partials] at h
  change p 1*pd 1 F z+(p 1*ξ)*pd 2 F z=1*F z at h
  have dz : deriv Vc ξ=pd 2 F z := by rw [show deriv Vc ξ=_ from j.2,inv_mul_cancel₀ nr,one_mul]
  refine ⟨j.1,?_,dz.symm⟩
  rw [dz];change pd 1 F z=(p 1)⁻¹*F z-ξ*pd 2 F z
  field_simp [nr];linear_combination h

/-- In the degree-minus-one shape profile, the physical Cartesian first
derivatives scale by the square of the marked radius. -/
theorem pole_shape_slope_jet {F : V → ℝ} {p : V} {ξ : ℝ} (a : poleEulerAt F (-1) (poleSlopePoint p ξ)) :
    let A:=poleSlopeProfile p (p 1) F
    let z:=poleSlopePoint p ξ
    AnalyticAt ℝ A ξ ∧ (p 1)^2*pd 1 F z= -A ξ-ξ*deriv A ξ ∧ (p 1)^2*pd 2 F z=deriv A ξ := by
  intro A z
  have j:=pole_slope_jet (c:=p 1) a.1
  have h:=a.2.self_of_nhds
  rw [pole_euler_partials] at h
  change p 1*pd 1 F z+(p 1*ξ)*pd 2 F z= -1*F z at h
  refine ⟨j.1,?_,?_⟩ <;> rw [show deriv A ξ=_ from j.2]
  · change _= -(p 1*F z)-ξ*(p 1*p 1*pd 2 F z);linear_combination p 1*h
  · ring

/-- A spatial partial of an analytic Euler reading has weight one lower.
Differentiation takes place on the open three-dimensional chart. -/
theorem pole_euler_partial_weight {F : V → ℝ} {w : ℝ} {p : V} (a : poleEulerAt F w p)
    {k : Fin 3} (space : k≠0) : poleEulerAt (pd k F) (w-1) p := by
  refine ⟨null_partial_analytic a.1 k,?_⟩
  have eq : (fun z : V=>z 1*pd 1 F z+z 2*pd 2 F z) =ᶠ[𝓝 p] (fun z=>w*F z) :=
    a.2.mono fun z hz=>(pole_euler_partials F z).symm.trans hz
  filter_upwards [eventually_eventually_nhds.mpr eq,a.1.eventually_analyticAt] with y near an
  let x (m : Fin 3) :=fun z : V=>z m
  have ax (m) : DifferentiableAt ℝ (x m) y := (ContinuousLinearMap.proj m : V →L[ℝ] ℝ).differentiableAt
  have dd (m) := (null_partial_analytic an m).differentiableAt
  have proj (m) : pd k (x m) y=basisVector k m := by unfold pd x;exact DFunLike.congr_fun (ContinuousLinearMap.proj m : V →L[ℝ] ℝ).fderiv _
  have J:=pd_congr near k
  rw [(null_partial_rules (f:=fun z=>x 1 z*pd 1 F z) (g:=fun z=>x 2 z*pd 2 F z) ((ax 1).mul (dd 1)) ((ax 2).mul (dd 2)) k).1,
    (null_partial_rules (ax 1) (dd 1) k).2.2,(null_partial_rules (ax 2) (dd 2) k).2.2,
    (null_partial_rules (f:=fun _=>w) (differentiableAt_const _) an.differentiableAt k).2.2,proj,proj,
    show pd k (fun _ : V=>w) y=0 by simp [pd],zero_mul,zero_add,
    pd_commute an.contDiffAt k 1,pd_commute an.contDiffAt k 2] at J
  rw [pole_euler_partials]
  fin_cases k <;> simp_all [basisVector,x] <;> linarith only [J]
end
end Ericksen.OneTwist
