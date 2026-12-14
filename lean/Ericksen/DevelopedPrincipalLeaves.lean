import Ericksen.PhysicalLeafMetrics
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Physical D.1 chart data for the spatial ruler and the actual inverse
placement. The logarithms u and v describe lapse and second leaf length.
Both surviving signed helicities and both full metrics are measured. -/
def physicalLeafPair {d : V} (f : BasedFrame d) (F J : Chart) (u v P Q : V → ℝ) : Prop :=
  placed F F.base.coords=f.point ∧ J.base.coords=F.base.coords ∧ placed J=inverseCoord f.chart ∘ placed F ∧
    ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y ∧
      pd 1 P y=0 ∧ pd 2 Q y=0 ∧
      directorHelicity (principalColumn f.axes 1) (placed F y)=Real.exp (-(2*u y+2*v y))*pd 2 P y ∧
      directorHelicity (principalColumn f.axes 2) (placed F y)= -(Real.exp (2*v y)*pd 1 Q y) ∧
      ∀ S T,Tilt.derivativeMetric (placed F) y S T=fullLeafMetric u v P Q (fun _=>1) y S T ∧
        Tilt.derivativeMetric (placed J) y S T=fullLeafMetric u v P Q ![(d 0)⁻¹,(d 1)⁻¹,(d 2)⁻¹] y S T

/-- Closed projector work, a simple positive fixed spectrum, and a single
integrable principal plane suffice for the physical common coordinates.
The two non-normal twists may both survive in this construction. -/
theorem developed_principal_leaf_pair {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0) :
    ∃ F J u v P Q,physicalLeafPair f F J u v P Q := by
  obtain ⟨p,sum,bal,reg⟩:=physical_leaf_pressures f inj
  let a:=fun i=>pressureLeafForm (principalColumn f.axes i) (p i)
  have sm : ∀ᶠ y in 𝓝 f.point,∀ i,ContDiffAt ℝ ∞ (a i) y := by
    filter_upwards [reg,f.frame] with y h fr
    exact fun i=>pressure_leaf_form_smooth (contDiffAt_pi.mpr fun j=>by simpa only [principalColumn_apply] using fr.2.2.2 j i) (h i)
  obtain ⟨F,P,Q,pt,laws⟩:=oriented_leaf_coordinates sm
    (pressure_leaf_orientation f.axes p f.point f.frame.self_of_nhds.1) (physical_leaf_cyclic f sum bal normal)
  obtain ⟨J,jb,jc⟩:=compose_leaf_charts (reciprocalChart f.chart) F pt
  let u:=fun x=> -p 0 (placed F x)
  let v:=fun x=> -p 2 (placed F x)
  have lim : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 f.point) := pt ▸ (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt.tendsto
  refine ⟨F,J,u,v,P,Q,pt,jb,jc,?_⟩
  filter_upwards [laws,lim.eventually reg,F.openSource.mem_nhds F.hasBase,lim.eventually (measured_leaf_rulers f pos),
    lim.eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))] with y h sy hy met target
  obtain ⟨sp,sq,px,qy,py,qx,read⟩:=h
  let z:=placed F y
  have sf : ContDiffAt ℝ ∞ (placed F) y := F.smooth.contDiffAt (F.openSource.mem_nhds hy)
  have undo (h r : ℝ) : Real.exp (-h)*(Real.exp h*r)=r := by rw [Real.exp_neg,inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  have exp₁ : -(2*u y+2*v y)= -(2*p 1 z) := by dsimp [u,v,z];linarith only [sum (placed F y)]
  have exp₂ : 2*v y= -(2*p 2 z) := by dsimp [v,z];ring
  refine ⟨((sy 0).comp y sf).neg,((sy 2).comp y sf).neg,sp,sq,px,qy,?_,?_,?_⟩
  · rw [py,exp₁];exact (undo _ _).symm
  · rw [qx,exp₂,mul_neg,neg_neg];exact (undo _ _).symm
  intro S T
  let M:=fderiv ℝ (placed F) y
  have formula:=physical_leaf_metric_formula f.axes p F (sum z) read
  have m:=met (M S) (M T)
  refine ⟨m.1.trans (formula _ S T),?_⟩
  have di : DifferentiableAt ℝ (inverseCoord f.chart) (placed F y) := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds target)).differentiableAt (by decide)
  change dot (fderiv ℝ (placed J) y S) (fderiv ℝ (placed J) y T)=_
  rw [jc,show placed (reciprocalChart f.chart)=inverseCoord f.chart from rfl,fderiv_comp y di (sf.differentiableAt (by decide))]
  have w : (fun i=>(d i)⁻¹)=(![(d 0)⁻¹,(d 1)⁻¹,(d 2)⁻¹] : V) := by funext i;fin_cases i <;> rfl
  exact (m.2.trans (formula _ S T)).trans (congrArg (fun W=>fullLeafMetric u v P Q W y S T) w)

/-- With a specified integrable normal label, exactly one surviving
transverse helicity on a neighborhood contradicts the two physical
Cartesian rulers. All pressure, coframe, and curvature data are derived. -/
theorem physical_leaf_transverse_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0)
    (one : ∀ᶠ y in 𝓝 f.point,
      (directorHelicity (principalColumn f.axes 1) y≠0 ∧ directorHelicity (principalColumn f.axes 2) y=0) ∨
      (directorHelicity (principalColumn f.axes 1) y=0 ∧ directorHelicity (principalColumn f.axes 2) y≠0)) : False := by
  obtain ⟨F,J,u,v,P,Q,pt,base,_,law⟩:=developed_principal_leaf_pair f pos inj normal
  have lim : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 f.point) := pt ▸ (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt.tendsto
  have unit : (d 0)⁻¹*(d 1)⁻¹*(d 2)⁻¹=1 := by
    have h:=congrArg Inv.inv (based_pressure_volume f)
    simpa only [Fin.prod_univ_three,mul_inv,inv_one] using h
  apply no_isolated_leaf_shear F J base (law.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    (inv_pos.mpr (pos 1)) (inv_pos.mpr (pos 2)) (inv_pos.mpr (pos 0))
    (inv_injective.ne (inj.ne (by decide))) (inv_injective.ne (inj.ne (by decide))) (inv_injective.ne (inj.ne (by decide)))
    unit (law.mono fun _ h=>⟨h.2.2.2.2.1,h.2.2.2.2.2.1⟩) _ (law.mono fun _ h=>h.2.2.2.2.2.2.2.2)
  filter_upwards [lim.eventually one,law] with y active h
  obtain ⟨_,_,_,_,_,_,a,b,_⟩:=h
  simpa only [a,b,ne_eq,neg_eq_zero,mul_eq_zero,Real.exp_ne_zero,false_or] using active
end
end Ericksen.OneTwist
