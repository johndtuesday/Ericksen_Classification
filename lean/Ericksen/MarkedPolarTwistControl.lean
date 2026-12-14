import Ericksen.PolarPhysicalTwistEstimates
import Ericksen.PolarTwistSourceBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Bounds for true Cartesian helicities, bracket twists, axial director
components differentiated in every coordinate, and both algebraic sources. -/
def PoleTwistControl {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e t M F : ℝ) : Prop :=
  ∀ z : poleSide e,poleSideRadius z≤t → let y:=poleUnitLabel z.val;let f:=g.frame y;let p:=tubeLogPosition y
    let h:=fun b=>directorHelicity (poleDirector f b) p
    (∀ b,|h b|≤M ∧ |principalTwist (fun x=>(materialColumns f (placed f.chart x)).transpose) b p|≤M ∧
      ∀ j : Fin 3,|fderiv ℝ (poleDirector f b) p (basisVector j) 2|≤M) ∧
    |poleTwistSource d 1 h|≤F ∧ |poleTwistSource d d h|≤F

/-- Both fixed-spectrum quadratic expressions are bounded on the same
physical unit-shell cap as all three helicities. -/
theorem pole_twist_control {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) : ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ M F : ℝ,0≤M ∧ 0≤F ∧ PoleTwistControl g e t M F := by
  obtain ⟨t,pt,ts,M,pM,bd⟩:=pole_developed_physical_twists pos inj g H E L
  let C:=(fun w : V=>(∑ i,|w i*poleSpectrumDerivative d i|)*M^2/2)
  have pc : 0≤C 1:=by dsimp [C];positivity
  refine ⟨t,pt,ts,M,max (C 1) (C d),pM,pc.trans (le_max_left ..),?_⟩
  intro z sm y f p h
  have b:=bd z sm
  exact ⟨fun k=>⟨(b k).2.1,(b k).1,(b k).2.2⟩,
    (pole_twist_source_bound d 1 h pM (fun k=>(b k).2.1)).trans (le_max_left ..),
    (pole_twist_source_bound d d h pM (fun k=>(b k).2.1)).trans (le_max_right ..)⟩

/-- The normalized fully twisting mark yields a nonextendible end carrying
the pressure trace and the common three-twist estimate. -/
theorem marked_polar_twist_control {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S),
        PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ PoleAlignedPressureTrace g e ∧
        ∃ t M F : ℝ,0<t ∧ 0≤M ∧ 0≤F ∧ PoleTwistControl g e t M F := by
  obtain ⟨U,w,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,tr⟩:=
    marked_polar_pressure_trace pos inj D Y q cd cy f unit off law twist
  have saved:=tr
  obtain ⟨i,s,δ,B,L,v,pv,_,_⟩:=saved
  have dp (j) : 0<(d j)⁻¹:=inv_pos.mpr (pos j)
  have di : Function.Injective (fun j=>(d j)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  obtain ⟨t,pt,_,M,F,pM,pF,bd⟩:=pole_twist_control dp di g H E L
  exact ⟨U,w,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,tr,min t v,M,F,lt_min pt pv,pM,pF,
    fun z small=>bd z (small.trans (min_le_left ..))⟩

end
end Ericksen.Plane.Dilation
