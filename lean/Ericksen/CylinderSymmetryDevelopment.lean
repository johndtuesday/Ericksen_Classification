import Ericksen.PhysicalCylinderMotions
import Ericksen.OppositePolarBand
import Ericksen.LevelSphereRotation
import Ericksen.MaterialTranslationDevelopment

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
noncomputable section

/-- The linear flow fixes any vector annihilated by the infinitesimal rotation. -/
theorem killing_flow_fixes_axis (g : Generator 0) {Z : V} (axis : g.rotation Z=0) (t : ℝ) : linearPart g t Z=Z := by
  have d (s : ℝ) : HasDerivAt (fun r=>linearPart g r Z) 0 s:=by simpa only [rotation_commutes_spin,axis,map_zero] using rotate_time g s Z
  simpa only [rotation_zero] using is_const_of_deriv_eq_zero (fun s=>(d s).differentiableAt) (fun s=>(d s).deriv) t 0

/-- Every finite rotation about the physical axis transports both columns. -/
theorem axis_rotation_preserves_columns (Z C : V) (t : ℝ) :
    preservesCylinderColumns (flowMotion (sphereRotation C Z) t) Z C := by
  let g:=sphereRotation C Z
  have ker : g.rotation Z=0:=cross_self Z
  constructor
  · exact (matrix_action g t Z).trans (killing_flow_fixes_axis g ker t)
  · intro x
    change (crossProduct Z) (_-C)=_
    rw [flowMotion_act,←sphere_rotation_field]
    change g.field (act g t x)=(rotationMatrix g t).mulVec (crossProduct Z (x-C))
    rw [←sphere_rotation_field,matrix_action];exact velocity_transport g t x

/-- The constant axial generator has the stated displacement at every time. -/
theorem axis_translation_flow (Z x : V) (t : ℝ) :
    act (KillingData.generator (0,Z)) t x=x+t • Z := by
  let g:=KillingData.generator (0,Z)
  have fld (v) : g.field v=Z:=by simp [g,KillingData.generator_field,KillingData.field]
  apply flow_unique g isOpen_univ isPreconnected_univ (I:=univ) (r₀:=0) (a:=fun s=>act g s x) (b:=fun s=>x+s • Z)
    (fun s _=>act_time g s x) _ (mem_univ _) _ (mem_univ t)
  · intro s _;rw [fld];simpa using ((hasDerivAt_id s).smul_const Z).const_add x
  · simp [act_zero]

/-- All axial translations transport both columns, including the centered
rotation field at every off-axis point. -/
theorem axis_translation_preserves_columns (Z C : V) (t : ℝ) :
    preservesCylinderColumns (flowMotion (KillingData.generator (0,Z)) t) Z C := by
  let g:=KillingData.generator ((0:V),Z)
  have rot (v : V) : (flowMotion g t).Q.mulVec v=v:=(matrix_action g t v).trans (killing_flow_fixes_axis g (by simp [g,KillingData.generator]) t)
  refine ⟨rot _,fun x=>?_⟩
  change cylinderTurn Z C ((flowMotion g t).act x)=_
  rw [rot,flowMotion_act,axis_translation_flow]
  simp [cylinderTurn,show x+t • Z-C=x-C+t • Z by abel]

/-- Differentiate the finite metric law at time zero. Its moving Cartesian
test vectors contribute both terms of the Lie derivative. -/
theorem killing_of_finite_metric_flow {f : V → V} {x : V} (g : Generator 0) (sf : ContDiffAt ℝ 2 f x)
    (pres : ∀ᶠ t : ℝ in 𝓝 0,∀ v w : V,
      Ericksen.Tilt.derivativeMetric f (act g t x) (linearPart g t v) (linearPart g t w)=Ericksen.Tilt.derivativeMetric f x v w) :
    Ericksen.Tilt.kills (Ericksen.Tilt.derivativeMetric f) g.field x := by
  let J:=fderiv ℝ f
  have dj : DifferentiableAt ℝ J x:=(sf.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have ax : HasDerivAt (fun t=>act g t x) (g.field x) 0:=by simpa only [act_zero] using act_time g 0 x
  have dt (v : V) : HasDerivAt (fun t=>linearPart g (-t) v) (-(g.rotation v)) 0:=by
    simpa [rotation_zero] using (rotate_time g (-(0:ℝ)) v).scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have dg : fderiv ℝ g.field x=g.rotation:=by
    have eq : g.field=fun y=>g.rotation y+g.translation:=by funext y;simp [Generator.field]
    rw [eq];exact (g.rotation.hasFDerivAt.add_const _).fderiv
  intro v w
  let R:=fun y=>Ericksen.Tilt.derivativeMetric f y v w
  have dr : DifferentiableAt ℝ R x:=(lower.differentiableAt.comp x (dj.clm_apply (differentiableAt_const v))).clm_apply (dj.clm_apply (differentiableAt_const w))
  have lhs:=(show HasFDerivAt R (fderiv ℝ R x) (act g 0 x) by simpa only [act_zero] using dr.hasFDerivAt).comp_hasDerivAt 0 ax
  have L (v : V) := (J x).hasFDerivAt.comp_hasDerivAt 0 (dt v)
  have rhs:=((lower.hasFDerivAt.comp_hasDerivAt 0 (L v)).clm_apply (L w))
  have e : (fun t=>dot (J x (linearPart g (-t) v)) (J x (linearPart g (-t) w))) =ᶠ[𝓝 0] R ∘ fun t=>act g t x := by
    filter_upwards [pres] with t val
    simpa only [←rotation_add,add_neg_cancel,rotation_zero,R,Ericksen.Tilt.derivativeMetric,J] using (val (linearPart g (-t) v) (linearPart g (-t) w)).symm
  have d:=lhs.unique (rhs.congr_of_eventuallyEq e.symm)
  simp only [Function.comp_apply,neg_zero,rotation_zero,map_neg,act_zero] at d
  change fderiv ℝ R x (g.field x)= -dot (J x (g.rotation v)) (J x w) + -dot (J x v) (J x (g.rotation w)) at d
  change fderiv ℝ R x (g.field x)+dot (J x (fderiv ℝ g.field x v)) (J x w)+dot (J x v) (J x (fderiv ℝ g.field x w))=0
  rw [dg,d];ring

/-- A smooth Killing field for the actual inverse metric develops to a
single reference-space Euclidean generator even when the marked current
particle differs from the chart's original base. -/
theorem inverse_killing_development {c : Chart} {x : V} (hx : x∈c.target) (g : Generator 0)
    (law : ∀ᶠ y in 𝓝 x,Ericksen.Tilt.kills (Ericksen.Tilt.derivativeMetric (inverseCoord c)) g.field y) :
    ∃ h : Generator 0,∀ᶠ y in 𝓝 x,fderiv ℝ (inverseCoord c) y (g.field y)=h.field (inverseCoord c y) := by
  let f:=inverseCoord c;let l:=placed c;let o:=f x
  let H:=(fun y=>fderiv ℝ f y (g.field y)) ∘ l
  have sf {y : V} (hy : y∈c.target) : ContDiffAt ℝ 2 f y:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)
  have sl {y : V} (hy : y∈c.source) : DifferentiableAt ℝ l y:=(c.smooth.contDiffAt (c.openSource.mem_nhds hy)).differentiableAt (by decide)
  have left {y : V} (hy : y∈c.target) : l (f y)=y:=congrArg Current.coords (c.rightInv _ hy)
  have right {y : V} (hy : y∈c.source) : f (l y)=y:=congrArg Material.coords (c.leftInv _ hy)
  have dk (y : V) : DifferentiableAt ℝ g.field y:=by
    have eq : g.field=fun y=>g.rotation y+g.translation:=by funext y;simp [Generator.field]
    rw [eq];exact g.rotation.differentiableAt.add_const _
  have rel {y : V} (hy : y∈c.target) : H ∘ f =ᶠ[𝓝 y] fun q=>fderiv ℝ f q (g.field q) :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hy) fun q h=>by change fderiv ℝ f (l (f q)) (g.field (l (f q)))=_;rw [left h]
  have ho:=c.inverseMapsTo _ hx
  have tend : Tendsto l (𝓝 o) (𝓝 x):=by
    have t : Tendsto l (𝓝 o) (𝓝 (l (f x))):=(sl ho).continuousAt.tendsto
    rwa [left hx] at t
  have regs : ∀ᶠ y in 𝓝 o,DifferentiableAt ℝ H y ∧ rate (fderiv ℝ H y) 0:=by
    filter_upwards [c.openSource.mem_nhds ho,tend.eventually law] with y hy kills
    have h:=c.mapsTo _ hy
    have dh : DifferentiableAt ℝ H y:=(((sf h).fderiv_right (m:=1) (by decide)).differentiableAt le_rfl |>.clm_apply (dk _)).comp y (sl hy)
    have onto : Function.Surjective (fderiv ℝ f (l y)):=by
      intro v
      have eq : f ∘ l =ᶠ[𝓝 y] id:=Filter.mem_of_superset (c.openSource.mem_nhds hy) fun _ h=>right h
      have ee:=eq.fderiv_eq (𝕜:=ℝ);rw [fderiv_comp y ((sf h).differentiableAt (by decide)) (sl hy),fderiv_id] at ee
      exact ⟨_,DFunLike.congr_fun ee v⟩
    have atf : DifferentiableAt ℝ H (f (l y)):=by rwa [right hy]
    have eq : rate (fderiv ℝ H (f (l y))) 0:=Ericksen.Tilt.pushforward_rate f g.field H (sf h) onto (dk _) atf (rel h) kills
    rw [right hy] at eq;exact ⟨dh,eq⟩
  obtain ⟨h,eq,_⟩:=Ericksen.Tilt.generator_of_differentiable_killing H o regs
  exact ⟨h,(rel hx).symm.trans ((sf hx).continuousAt.tendsto.eventually eq)⟩
end
end Ericksen.Variable
