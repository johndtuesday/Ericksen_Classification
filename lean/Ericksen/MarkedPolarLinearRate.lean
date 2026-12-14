import Ericksen.PolarUniformShellDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Physical phase estimates on one end, including the two signed finite
balances, uniform linear envelopes and the genuine Cartesian derivative. -/
structure PoleVerifiedPhaseBounds {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop where
  shell : PoleEndPhaseControl g e
  finite : PoleFiniteSubsequence g e
  transverse : PoleLinearControl g e
  full : ∃ K : ℝ,0≤K ∧ ∀ s∈Ioc (0:ℝ) (1/2),
    poleEnvelope (@poleSideRadius e) (fun z : poleSide e=>poleFullShellReading g z.val) s≤K*s
  scaled : PoleAnnularControl g e
  derivative : PoleHorizontalDerivativeControl g e

/-- On a classified physical polar end all finite, linear and annular
rate statements hold without assuming a balance cover or jet bounds. -/
theorem pole_verified_phase_bounds {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (H : PoleMatchedDevelopment g) {e : ℝ}
    (pole : e=0 ∨ e=Real.pi) (E : PoleEndPhaseControl g e) : PoleVerifiedPhaseBounds g e := by
  have finite:=pole_developed_finite_subsequence pos inj g H pole
  have smooth:=pole_end_annular_control pos inj g H pole E
  exact ⟨E,finite,E.linear_of_balances finite,E.full_linear_of_balances finite,smooth,pole_end_physical_derivative g H pole smooth⟩

/-- From the original normalized fully twisting mark, choose one actual
reciprocal development and nonextendible end. Its transverse and full
shell phases have the linear rate. All fixed scaled orders on annular
patches and one horizontal Cartesian derivative bound follow there. -/
theorem marked_polar_linear_rate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S),
        PoleVerifiedPhaseBounds g e := by
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,bad⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨p,ch,phys,_⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
  have dp (i) : 0<(d i)⁻¹:=inv_pos.mpr (pos i)
  have di : Function.Injective (fun i=>(d i)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  obtain ⟨g⟩:=developed_polar_family dp di (poleSeedBand p Y D 0 cy) q rfl cd U ort det ω spin _ phys
  obtain ⟨h,_,spirals⟩:=unit_shell_spiral_tangents pos inj cd ort det spin track rfl rfl rfl g phys
  let H : PoleMatchedDevelopment g:=⟨rfl,cd,ort,det,spin,phys⟩
  have E:=pole_end_phase_control dp di g rfl cd ort det spin phys e pole (spirals e pole bad)
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,pole_verified_phase_bounds dp di g H pole E⟩

end
end Ericksen.Plane.Dilation
