import Ericksen.PolarAlignedPressureTrace

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- A linear uniform cap error implies convergence along every sequence of lifted
points tending to radius zero, including unbounded winding. -/
theorem pole_pressure_trace_sequence {e t C p : ℝ} (pt : 0<t) (P : V→ℝ)
    (trace : ∀ z : poleSide e,poleSideRadius z≤t → |P (poleUnitLabel z.val)-p|≤C*poleSideRadius z)
    (z : ℕ→poleSide e) (shrinks : Tendsto (fun n=>poleSideRadius (z n)) atTop (𝓝 0)) :
    Tendsto (fun n=>P (poleUnitLabel (z n).val)) atTop (𝓝 p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg)
    ((shrinks.eventually (Iio_mem_nhds pt)).mono fun n hn=>show dist _ _≤C*poleSideRadius (z n) from trace _ (le_of_lt hn))
  simpa using shrinks.const_mul C

/-- One label and one physical cap carry the Cartesian gradient bound, the
force bound, and the uniform trace for the global pressure anchored at zero. -/
def PoleAlignedPressureTrace {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e : ℝ) : Prop :=
  ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ K C p : ℝ,0≤K ∧ 0≤C ∧
    PoleCartesianProjectorBound g e i t K ∧ PoleAlignedForceBound g e i t (3*K) ∧
    ∃ P : V→ℝ,P 0=0 ∧ (∀ x,HasFDerivAt P ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i)
      (tubeLogPosition x)).comp (fderiv ℝ tubeLogPosition x)) x) ∧
      ∀ z : poleSide e,poleSideRadius z≤t → |P (poleUnitLabel z.val)-p|≤C*poleSideRadius z

/-- The pressure trace, force and projector bounds follow on the very same
nonextendible end of a reciprocal development of the original fully twisting mark. -/
theorem marked_polar_pressure_trace {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S),
        PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ PoleAlignedPressureTrace g e := by
  obtain ⟨U,spinRate,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,_⟩:=
    marked_polar_projector_alignment pos inj D Y q cd cy f unit off law twist
  have dp (j) : 0<(d j)⁻¹:=inv_pos.mpr (pos j)
  have di : Function.Injective (fun j=>(d j)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  obtain ⟨t,pt,ts,K,pK,grad,force⟩:=pole_developed_aligned_force dp di g H E L
  obtain ⟨v,pv,vs,P,zero,deriv,p₀,C,pC,trace⟩:=pole_developed_aligned_pressure_trace dp di g H pole E L 0
  exact ⟨U,spinRate,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,min t v,lt_min pt pv,
    (min_le_left ..).trans ts,K,C,p₀,pK,pC,fun z sm=>grad z (sm.trans (min_le_left ..)),
    fun z sm=>force z (sm.trans (min_le_left ..)),P,zero,deriv,fun z sm=>trace z (sm.trans (min_le_right ..))⟩

end
end Ericksen.Plane.Dilation
