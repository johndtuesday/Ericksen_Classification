import Ericksen.PolarAxialProjectorRate
import Ericksen.PolarAxialStressDerivative
import Ericksen.PolarSeparatedBlockDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The same selected label, pole and width carry the isolation gap, the
quadratic and mixed stress estimates and the quadratic speed-ratio error. -/
def PoleSelectedProjector {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop :=
  ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ ∃ C : ℝ,0≤C ∧ PoleProjectorBlocks g e i s C ∧
    PoleAxisProjectorRate g e i s C ∧ ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤s →
      |poleShellRatio g z.val-d i|≤K*(poleSideRadius z)^2

/-- Starting at the original normalized fully twisting mark, select one
nonextendible end and one realized reciprocal development carrying both
the phase estimates and all the fixed-label alignment conclusions. -/
theorem marked_polar_projector_alignment {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S),
        PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ PoleSelectedProjector g e := by
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,bad⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨p,ch,phys,_⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
  have dp (i) : 0<(d i)⁻¹:=inv_pos.mpr (pos i)
  have di : Function.Injective (fun i=>(d i)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  obtain ⟨g⟩:=developed_polar_family dp di (poleSeedBand p Y D 0 cy) q rfl cd U ort det ω spin _ phys
  obtain ⟨h,_,spirals⟩:=unit_shell_spiral_tangents pos inj cd ort det spin track rfl rfl rfl g phys
  let H : PoleMatchedDevelopment g:=⟨rfl,cd,ort,det,spin,phys⟩
  have E:=pole_end_phase_control dp di g rfl cd ort det spin phys e pole (spirals e pole bad)
  have phase:=pole_verified_phase_bounds dp di g H pole E
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,phase,pole_developed_axial_projector_rate dp di g H pole phase⟩


end
end Ericksen.Plane.Dilation
