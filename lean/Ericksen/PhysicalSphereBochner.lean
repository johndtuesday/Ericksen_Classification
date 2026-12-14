import Ericksen.PhysicalSphereHessian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Commutator on a twice differentiable scalar in the actual sphere frame. -/
theorem sphere_scalar_commutes (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) (f : V → ℝ) (df : ContDiffAt ℝ 2 f x) :
    let X:=sphereField T p 0
    let Y:=sphereField T p 1
    along X (along Y f) x-along Y (along X f) x=
      -sphereConnection T p 0 x*along X f x-sphereConnection T p 1 x*along Y f x := by
  intro X Y
  rw [commutes_on_scalar X Y f x df (sphere_connection_regular T p x hr hv reg 0).1
    (sphere_connection_regular T p x hr hv reg 1).1,sphere_angular_bracket T p x hr hv reg,map_sub,map_smul,map_smul];rfl

/-- Forward spherical Poisson law in every radial ruler at a material point. -/
def materialSpherePoisson (F : V → V) (p q : V) (S : ℝ) (x : V) : Prop :=
  ∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
    sphereRadiusLaplacian F p q r E+6*radiusRatio F p q r E 0 0=S

/-- The two gradient-speed derivatives recover both connection coefficients
from centered homogeneity and the forward spherical Poisson trace. -/
theorem physical_sphere_connection {F : V → V} (p q x : V) (S : ℝ) (hr : 0<coneRadius p x)
    (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (law : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) (po : materialSpherePoisson F p q S x) :
    let T:=pullMetric F
    let v:=coneSpeed T p
    along (sphereField T p 1) v x=v x*sphereConnection T p 0 x ∧
    along (sphereField T p 0) v x=S-6*coneReading T p x-v x*sphereConnection T p 1 x := by
  intro T v
  let B:=coneFrame T p x
  let r:=coneRadius p x
  have mt:=cone_pull_metric_regular reg
  have R:=cone_frame_regular T p x hr hv mt
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have ders : ∀ᶠ z in 𝓝 x,along (sphereField T p 0) (coneReading T p) z=v z ∧
      along (sphereField T p 1) (coneReading T p) z=0 := by
    filter_upwards [reg.eventually (by norm_num),eventually_eventually_nhds.mpr law,
      (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
      R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with z rg eu h₁ h₂
    exact sphere_reading_rates p q z h₁ h₂ rg eu
  have eq:=sphere_scalar_commutes T p x hr hv mt _ R.1
  dsimp only at eq
  rw [Tilt.along_eq (ders.mono fun _ h=>h.2),Tilt.along_eq (ders.mono fun _ h=>h.1),
    ders.self_of_nhds.1,ders.self_of_nhds.2] at eq
  have jets:=(physical_radius_angular_jets p q r hr.ne' B (pt ▸ reg.of_le (by decide)) (pt ▸ law)).2.2
  have hess:=sphere_hessian_diagonal T p x hr hv mt
  rw [Fin.sum_univ_two] at jets
  have joins := congrArg₂ (·+·) hess.1 hess.2
  have joined := joins.symm.trans jets
  have lap:=po r hr B ort pt
  have rr:=(radius_ratio_first_jet p q r hr.ne' B 0 (pt ▸ reg.differentiableAt (by decide))
    (by simpa [←show p+r • B 0=x from pt.symm,pt] using law.self_of_nhds)).1
  have ob:=(cone_gradient_readings T p hr B ort).1
  change radiusRatio F p q r B 0 0=sphereGram T p r B 0 0 at rr
  change coneReading T p (p+r • B 0)=sphereGram T p r B 0 0 at ob
  rw [←pt] at ob;rw [rr,←ob] at lap
  change along (sphereField T p 0) v x+v x*sphereConnection T p 1 x=_ at joined
  constructor
  · simp [along] at eq ⊢;linarith
  · linarith only [joined,lap]

/-- The physical commutator and Bochner equations for a=Xv and b=Yv,
with no shear, rank or Cramer determinant hypothesis. -/
def physicalSphereIdentities (T : V → Mat) (p : V) (S : ℝ) (x : V) : Prop :=
  let X:=sphereField T p 0
  let Y:=sphereField T p 1
  let v:=coneSpeed T p
  let a:=along X v
  let b:=along Y v
  let P:=S-6*coneReading T p x
  v x*(along X b x-along Y a x)= -P*b x ∧
  v x*(along X a x+along Y b x)=P^2-3*P*a x+2*((a x)^2+(b x)^2)-5*(v x)^2

/-- On a positive-radius, positive-speed physical germ, centered homogeneity
and the forward Poisson law imply both speed equations. The coefficient five
comes from differentiating S−6u and the computed unit curvature. -/
theorem physical_sphere_bochner {F : V → V} (p q x : V) (S : ℝ) (hr : 0<coneRadius p x)
    (hv : 0<coneSpeed (pullMetric F) p x) (reg : ContDiffAt ℝ 3 F x)
    (law : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) (po : ∀ᶠ z in 𝓝 x,materialSpherePoisson F p q S z) :
    physicalSphereIdentities (pullMetric F) p S x := by
  let T:=pullMetric F
  let X:=sphereField T p 0
  let Y:=sphereField T p 1
  let α:=sphereConnection T p 0
  let β:=sphereConnection T p 1
  let u:=coneReading T p
  let v:=coneSpeed T p
  let P:=fun z=>S-6*u z
  let a:=along X v
  let b:=along Y v
  have mt:=cone_pull_metric_regular reg
  have R:=cone_frame_regular T p x hr hv mt
  have dv:=R.2.2.1.differentiableAt (by decide)
  have du:=R.1.differentiableAt (by decide)
  have dα:=(sphere_connection_regular T p x hr hv mt 0).2
  have dβ:=(sphere_connection_regular T p x hr hv mt 1).2
  have pair : ∀ᶠ z in 𝓝 x,b z=v z*α z ∧ a z=P z-v z*β z := by
    filter_upwards [reg.eventually (by norm_num),eventually_eventually_nhds.mpr law,po,
      (cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr),
      R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv)] with z rg eu lap h₁ h₂
    exact physical_sphere_connection p q z S h₁ h₂ rg eu lap
  have comm : along X b x-along Y a x= -α x*a x-β x*b x:=sphere_scalar_commutes T p x hr hv mt v R.2.2.1
  have gauss : along X β x-along Y α x= -1-(α x)^2-(β x)^2:=sphere_gauss_equation T p x hr hv mt
  have tb : along Y b x=v x*along Y α x+α x*b x:=(Tilt.along_eq (pair.mono fun _ h=>h.1)).trans (Tilt.along_product _ dv dα)
  have data:=sphere_reading_rates p q x hr hv reg law
  have dP : DifferentiableAt ℝ P x:=(differentiableAt_const S).sub ((differentiableAt_const (6:ℝ)).mul du)
  have rate : along X P x= -6*v x := by
    change fderiv ℝ (fun z=>S-6*u z) x (X x)=_
    rw [fderiv_const_sub,fderiv_const_mul du]
    change -(6*along X u x)=_;rw [data.1];ring
  have na : along X a x= -6*v x-(v x*along X β x+β x*a x) := by
    rw [Tilt.along_eq (pair.mono fun _ h=>h.2)]
    change fderiv ℝ (fun z=>P z-v z*β z) x (X x)=_
    rw [fderiv_sub dP (dv.mul dβ)]
    change along X P x-along X (fun z=>v z*β z) x=_
    rw [rate,Tilt.along_product X dv dβ]
  change v x*(along X b x-along Y a x)= -P x*b x ∧ v x*(along X a x+along Y b x)=_
  constructor
  · rw [comm,pair.self_of_nhds.1,pair.self_of_nhds.2];ring
  · change v x*(along X a x+along Y b x)=(P x)^2-3*P x*a x+2*((a x)^2+(b x)^2)-5*(v x)^2
    rw [na,tb,pair.self_of_nhds.1,pair.self_of_nhds.2]
    linear_combination -(v x)^2*gauss

end
end Ericksen.Plane.Dilation
