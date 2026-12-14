import Ericksen.MaterialPeriodicGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A physical representative of a material forward germ carrying the fixed
ordered spectrum, the matched generators and the two ordered force slopes. -/
def materialRealizedAt (d : V) (c : MaterialCircleBand) (F : V → V) (x : V) : Prop :=
  ∃ f : BasedFrame d,f.chart.base.coords=x ∧ placed f.chart =ᶠ[𝓝 x] F ∧
    materialSlopePair f c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
    ∀ᶠ z in 𝓝 x,fderiv ℝ (placed f.chart) z (c.material.field z)=c.spatial.field (placed f.chart z)

/-- The geometry of a periodic material curve in the fixed band. The shifted
parameter is C², has a unit sphere-tangent velocity at each mark and obeys
the same acceleration bound there. -/
structure MaterialLoop (c : MaterialCircleBand) where
  point : ℝ → V
  period : ℝ
  positive : 0<period
  periodic : Function.Periodic point period
  band : ∀ t,point t-c.sourceCenter∈c.band
  regular : ∀ t,ContDiffAt ℝ 2 (fun s=>point (t+s)) 0
  unit : ∀ t,let v:=deriv (fun s=>point (t+s)) 0; dot v v=1
  tangent : ∀ t,dot (point t-c.sourceCenter) (deriv (fun s=>point (t+s)) 0)=0
  acceleration : ∀ t,‖deriv (deriv (fun s=>point (t+s))) 0‖≤c.accelerationBound

/-- An attained curve supplies eligible centers for every point on its image. -/
theorem material_loop_centers {d} (inj : Function.Injective d) {c : MaterialCircleBand}
    (L : MaterialLoop c) (F : V → V) (attained : ∀ x∈range L.point,materialRealizedAt d c F x) :
    ∀ x∈range L.point,∃ f : BasedFrame d,f.chart.base.coords=x ∧ materialCircleMember c f ∧
      placed f.chart =ᶠ[𝓝 x] F := by
  have frames (t : ℝ) : ∃ f : BasedFrame d,f.chart.base.coords=L.point t ∧
      placed f.chart =ᶠ[𝓝 (L.point t)] F ∧ MaterialCircleMark c f (fun s=>L.point (t+s)) := by
    obtain ⟨f,b,ag,sl,push⟩ := attained _ (mem_range_self t)
    exact ⟨f,b,ag,⟨b.symm ▸ L.band t,b.symm ▸ push,congrArg Prod.fst sl,congrArg Prod.snd sl,
      by simpa only [add_zero] using b.symm,L.regular t,L.unit t,by rw [b]; exact L.tangent t,L.acceleration t⟩⟩
  obtain ⟨a,_,reads⟩ := material_periodic_readings inj c F _ _ L.positive L.periodic frames
  rintro _ ⟨t,rfl⟩
  obtain ⟨f,b,ag,mk⟩ := frames t
  exact ⟨f,b,⟨a,t,_,mk,reads t f b ag mk⟩,ag⟩

/-- One material radius extends any attained loop across a retracting open
collar. It preserves the old germs on the loop and physically realizes all
points of the collar. The output can serve as the next loop's input. -/
theorem material_attained_extension {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ r>0,∀ (L : MaterialLoop c) (old : V → V) (U : Set V) (π : V → V),
    (∀ x∈range L.point,materialRealizedAt d c old x) → IsOpen U → range L.point⊆U →
    ContinuousOn π U → MapsTo π U (range L.point) → (∀ x∈range L.point,π x=x) →
    (∀ y∈U,y∈ball (π y) r) → ∃ F : V → V,AnalyticOnNhd ℝ F U ∧
      (∀ x∈range L.point,F =ᶠ[𝓝 x] old) ∧ ∀ y∈U,(jac F y).det=1 ∧ materialRealizedAt d c F y := by
  classical
  obtain ⟨r,pr,step⟩ := material_realized_collar_with_slopes pos inj c
  refine ⟨r,pr,?_⟩; intro L old U π actual op sub ct maps fix near
  choose f hf using fun x : range L.point=>material_loop_centers inj L old actual x x.property
  obtain ⟨F,an,ag,real⟩ := step _ U f old hf op π ct maps near
  refine ⟨F,an,fun x hx=>ag x (sub hx) (fix x hx),?_⟩
  intro y hy; obtain ⟨j,h,b,_,germ,sl,push⟩ := real y hy
  exact ⟨j,h,b,germ,sl,push⟩

end
end Ericksen.Plane.Dilation
