import Ericksen.PolarOpenTubeVanishing
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A normalized fully twisting mark supplies a nonextendible pole, complete
inward trajectories, and vanishing of one material twist on an open polar tube
in the developed reciprocal chart. -/
theorem marked_open_tube_vanishing {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S),
        PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧
          PoleQuantitativeAngles g e i ∧ ∃ j,j≠i ∧ PoleRadialLine g e j ∧ PoleCompletePrincipalLines g e j ∧ PoleOpenTubeVanishing g e j := by
  obtain ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,_⟩ :=
    marked_polar_projector_alignment pos inj D Y q cd cy f unit off law twist
  have dp (j) := inv_pos.mpr (pos j)
  have di : Function.Injective (fun j => (d j)⁻¹) := fun _ _ h => inj (inv_injective h)
  have rates:=pole_physical_quantitative_angles g dp di H pole E L
  obtain ⟨j,hj,line,lines,zero⟩:=pole_physical_open_tube_zero g dp di H pole E L
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,rates,j,hj,line,lines,zero⟩

end
end Ericksen.Plane.Dilation
