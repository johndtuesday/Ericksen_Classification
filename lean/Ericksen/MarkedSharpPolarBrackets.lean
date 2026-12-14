import Ericksen.PoleDistanceRulerJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The sharp pole-distance bracket estimate and all fixed ordered derivative
bounds from an original normalized fully twisting off-axis physical mark. The
developed reciprocal family and its branch at the specified mark are retained.
The slab, angle and radius are quantified after that family has been constructed. -/
theorem marked_sharp_polar_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun j=>(d j)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ (g : DevelopedPolarFamily (fun j=>(d j)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S))
        (h : V→BasedFrame (fun j=>((d j)⁻¹)⁻¹)),(∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x) ∧
      ∀ l H : ℝ,0<l → l≤H → ∃ C>0,∃ r>0,∀ word : List (Fin 3),∃ L : ℝ,∀ u t s : ℝ,
        0<u → u≤min 1 l → |s|∈Icc l H →
        let a:=h ![Real.log u,t,s];let d':=fun j=>((d j)⁻¹)⁻¹
        let X:=chartReading a.chart d' a.axes u a.point
        u*‖brackets a.state‖≤C ∧ ‖cartesianWord word X 0‖≤L ∧
          ∃ A : V→RulerData,AnalyticOnNhd ℝ A (ball (0:V) r) ∧ A =ᶠ[𝓝 (0:V)] X := by
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,blocked⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨p,ch,phys,_⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
  let c:=poleSeedBand p Y D 0 cy
  have pi' (i) : 0<(d i)⁻¹:=inv_pos.mpr (pos i)
  have inj' : Function.Injective (fun i=>(d i)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  have pi'' (i) : 0<((d i)⁻¹)⁻¹:=inv_pos.mpr (pi' i)
  have inj'' : Function.Injective (fun i=>((d i)⁻¹)⁻¹):=fun _ _ eq=>inj' (inv_injective eq)
  obtain ⟨g⟩:=developed_polar_family pi' inj' c q rfl cq U ort det ω spin _ phys
  obtain ⟨h,hh,sharp⟩:=developed_sharp_polar_brackets pi' inj' g rfl cq ort det spin phys
  refine ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,blocked,ch,g,h,hh,?_⟩
  intro l H pl ord
  obtain ⟨C,pC,bd⟩:=sharp l H pl ord
  obtain ⟨r,pr,charts⟩:=uniform_joint_ruler_charts _ (compact_boundedBasedData _ (isolated_both_rulers pi'' inj'').1 pC.le)
  refine ⟨C,pC,r,pr,?_⟩
  intro w
  obtain ⟨L,wb⟩:=bounded_physical_ruler_word pi'' inj'' C pC.le w
  refine ⟨L,?_⟩
  intro u t s pu us sh a d' X
  have bound:=bd u t s pu us sh
  obtain ⟨mem,eq,_⟩:=rescaled_frame_observation pi'' inj'' a u C pu bound
  obtain ⟨T,nh⟩:=charts _ mem
  have atb:=nh.self_of_nhds
  exact ⟨bound,wb a u pu bound,fun y=>T (y,X 0),fun y hy=>(atb.1 y hy).comp (f:=fun v : V=>(v,X 0)) (analyticAt_id.prod analyticAt_const),atb.2 X rfl eq⟩

end
end Ericksen.Plane.Dilation
