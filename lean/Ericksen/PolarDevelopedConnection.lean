import Ericksen.PolarChartConnection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Cartesian components of the relative orbit form on the physical horizontal
plane of a developed label. The original material field is posed in the
spin-adapted ruler before comparing it to the spatial field. -/
def poleDevelopedCartesian {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (z : V) : P :=
  fun i=>poleCartesianPhase (placed (g.frame z).chart) (polarRulerGenerator c.material U)
    c.spatial (tubeLogPosition z) (basisVector i)

/-- The unnormalized polar form of the actual development on a fixed-height
pole-distance section, with its original integer winding. -/
def poleDevelopedPhase {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℝ) (k : ℤ) (x : P) : P :=
  poleLogCovector x (poleDevelopedCartesian g (poleZoomLabel δ h k (sliceMap x)))

/-- The restored physical Cartesian point on the horizontal zoom section is
the chosen axial point plus the scale times the planar log-polar position. -/
theorem pole_section_restored {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (x : P) :
    tubeLogPosition (poleZoomLabel δ h k (sliceMap x))=![0,0,h]+δ • sliceMap (planar 1 0 x) := by
  rw [pole_zoom_position pd];congr 2;ext i;fin_cases i <;> simp [tubeLogPosition,cyl,sliceMap,planar]

/-- Coherence of ambient placement germs makes the developed form agree on
a neighborhood with a single differentiated finite chart. The target origin
is arbitrary and integer windings are retained. -/
theorem pole_developed_phase_germ {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (p : P) (target : V) :
    let z:=poleZoomLabel δ h k (sliceMap p)
    poleDevelopedPhase g δ h k =ᶠ[𝓝 p]
      poleChartZoomPhase (placed (g.frame z).chart) (polarRulerGenerator c.material U) c.spatial ![0,0,h] target δ := by
  let lab:=poleZoomLabel δ h k ∘ sliceMap
  let f:=g.frame (lab p)
  let F:=placed f.chart
  have ct : Continuous lab:=(pole_zoom_label_continuous δ h k).comp sliceMap.continuous
  filter_upwards [ct.continuousAt.eventually (g.coherent (lab p))] with x eq
  let y:=tubeLogPosition (lab x)
  have dz : DifferentiableAt ℝ (placed (g.frame (lab x)).chart) y:=by
    rw [show y=(g.frame (lab x)).chart.base.coords from (g.mark _).symm]
    exact ((g.frame (lab x)).chart.smooth.contDiffAt ((g.frame (lab x)).chart.openSource.mem_nhds (g.frame (lab x)).chart.hasBase)).differentiableAt (by decide)
  have df : DifferentiableAt ℝ F y:=dz.congr_of_eventuallyEq eq.symm
  have loc : y=![0,0,h]+δ • sliceMap (planar 1 0 x):=pole_section_restored pd h k x
  have same : poleDevelopedCartesian g (lab x)=fun i=>poleCartesianPhase F (polarRulerGenerator c.material U) c.spatial y (basisVector i):=by
    change (fun i=>poleCartesianPhase (placed (g.frame (lab x)).chart) _ _ y _)=_
    have value : placed (g.frame (lab x)).chart y=F y:=eq.self_of_nhds
    have deriv : fderiv ℝ (placed (g.frame (lab x)).chart) y=fderiv ℝ F y:=eq.fderiv_eq
    simp only [poleCartesianPhase,value,deriv]
  have read:=pole_chart_zoom_reading F (polarRulerGenerator c.material U) c.spatial _ target pd.ne' x 1 (loc ▸ df)
  simp only [one_smul,one_mul,←loc] at read
  change poleLogCovector x (poleDevelopedCartesian g (lab x))=_
  rw [same];exact read.symm

/-- Scalar normalization commutes with reading the developed physical
covector on the log-coordinate derivatives. -/
theorem pole_developed_phase_normalize {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℝ) (k : ℤ) (x : P) (u : ℝ) :
    u • poleDevelopedPhase g δ h k x=poleLogCovector x (u • poleDevelopedCartesian g (poleZoomLabel δ h k (sliceMap x))) := by
  funext i
  simp only [poleDevelopedPhase,poleLogCovector,Pi.smul_apply,smul_dotProduct,smul_eq_mul]

end
end Ericksen.Plane.Dilation
