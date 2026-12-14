import Ericksen.PolarPhysicalTiltGain
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The Cartesian angle conclusion on the unit shell, with one cap for the
two transverse labels, nonzero projection, and a unit-complex line angle. -/
def PoleCartesianAngleCap {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (e : ℝ) (i : Fin 3) (s : ℝ) : Prop :=
  ∃ t>0,t≤s ∧ ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤t →
    let f := g.frame (poleUnitLabel z.val)
    ∀ j,j≠i → 0<horizontalLengthSq (poleDirector f j f.chart.base.coords) ∧
      ‖horizontalLineAngle (poleDirector f j) f.chart.base.coords‖=1 ∧
      ‖poleHorizontalD (poleHorizontalD (horizontalLineAngle (poleDirector f j))) f.chart.base.coords‖≤K

/-- At either physical endpoint the six tilt estimates imply the actual
pressure-remainder and complex Cartesian angle estimates with no further analytic input. -/
theorem pole_endpoint_cartesian_angle {d c q U spinRate S e s δ B i}
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) : PoleCartesianAngleCap g e i s := by
  have tilt := pole_physical_tilt_gain pos inj g H pole E L
  have residual := pole_residual_jets_of_tilt_hessian pos inj g H E L tilt
  obtain ⟨t,pt,ts,K,pK,h⟩ := pole_angle_cap_of_jets pos inj g H E L residual
  exact ⟨t,pt,ts,K,pK,fun z hz j hj =>
    let h' := h z hz j hj
    ⟨h'.1,horizontal_line_angle_norm _ _ h'.1,h'.2⟩⟩

/-- A normalized fully twisting physical mark produces one nonextendible
genuine end of a realized reciprocal development carrying the sharp tilt and
complex-angle estimates. No endpoint, cap, or spectral label is supplied in advance. -/
theorem marked_polar_cartesian_angle {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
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
          PoleHorizontalTiltHessian g e i ∧ PoleCartesianAngleCap g e i s := by
  obtain ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,_⟩ :=
    marked_polar_projector_alignment pos inj D Y q cd cy f unit off law twist
  have dp (j) := inv_pos.mpr (pos j)
  have di : Function.Injective (fun j => (d j)⁻¹) := fun _ _ h => inj (inv_injective h)
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,
    pole_physical_tilt_gain dp di g H pole E L,pole_endpoint_cartesian_angle dp di g H pole E L⟩

/-- If the named colatitude lies outside the closed polar interval, the
sequential annular hypothesis is vacuous for every developed family. -/
theorem pole_annular_control_outside {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (outside : e<0 ∨ Real.pi<e) : PoleAnnularControl g e := by
  intro z near
  have lo : 0≤e := le_of_tendsto_of_tendsto' tendsto_const_nhds near (fun n => (z n).property.1.1.le)
  have hi : e≤Real.pi := le_of_tendsto_of_tendsto' near tendsto_const_nhds (fun n => (z n).property.1.2.le)
  exact (outside.elim (not_lt_of_ge lo) (not_lt_of_ge hi)).elim

/-- The formal label 2π selects the same hemisphere as zero even though
its sequential annular requirement has no approaching shell sequence. -/
theorem pole_two_pi_scope {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) :
    PoleAnnularControl g (2*Real.pi) ∧
      ∀ z : shellStrip,(0<Real.cos (2*Real.pi)*Real.cos z.val.1) ↔ (0<Real.cos 0*Real.cos z.val.1) := by
  exact ⟨pole_annular_control_outside g (Or.inr (by linarith [Real.pi_pos])),fun z => by simp⟩
end
end Ericksen.Plane.Dilation
