import Ericksen.PolarHorizontalPhaseDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The actual unit-sphere point projected into the Cartesian transverse
plane of the spin-adapted source ruler. -/
def poleShellPlanarPoint (z : shellStrip) : P :=fun i=>tubeLogPosition (poleUnitLabel z) i.castSucc

/-- Horizontal physical derivative of the two transverse phase components,
using the single actual chart germ at the specified unit-shell mark. -/
def poleShellPhaseJac {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (z : shellStrip) : P→L[ℝ]P :=
  let F:=placed (g.frame (poleUnitLabel z)).chart
  fderiv ℝ (poleHorizontalPhase F (polarRulerGenerator c.material U) c.spatial (Real.cos z.val.1)) (poleShellPlanarPoint z)

/-- At a moving mark with a recorded deck translation, the local chart,
Cartesian base and the differentiated normalized phase all use the original
sheet. A log-coordinate derivative bound then bounds the physical Jacobian. -/
theorem pole_shell_jacobian_bound {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (z : shellStrip) (θ : ℝ) (k : ℤ) (wind : θ+(k:ℝ)*(2*Real.pi)=z.val.2) (nh : Real.cos z.val.1≠0) (B : ℝ) :
    let δ:=Real.sin z.val.1
    let h:=Real.cos z.val.1
    let x : P:=![0,θ]
    ‖fderiv ℝ (fun y=>δ⁻¹ • poleDevelopedCartesian g (poleZoomLabel δ h k (sliceMap y))) x‖≤B →
      DifferentiableAt ℝ (poleHorizontalPhase (placed (g.frame (poleUnitLabel z)).chart) (polarRulerGenerator c.material U) c.spatial h)
        (poleShellPlanarPoint z) ∧ ‖poleShellPhaseJac g z‖≤4*B := by
  intro δ h x bound
  let f:=g.frame (poleUnitLabel z)
  let s:=poleSourceSection δ h
  let t:=polePairedSlice g δ h k f.point
  let Y:=polarRulerGenerator c.material U
  let F:=poleHorizontalPhase (placed f.chart) Y c.spatial h
  have pd : 0<δ:=Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2
  have lab : poleZoomLabel δ h k (sliceMap x)=poleUnitLabel z:=pole_zoom_unit_label z θ k wind
  have base : physicalPoint s x=f.chart.base.coords:=(pole_source_restores pd h k x).trans ((congrArg tubeLogPosition lab).trans (g.mark _).symm)
  have xyz : (![0,0,h]:V)+sliceMap (δ • planar 1 0 x)=tubeLogPosition (poleUnitLabel z):=by
    rw [map_smul,←lab];exact (pole_section_restored pd h k x).symm
  have xy : δ • planar 1 0 x=poleShellPlanarPoint z:=by
    ext i;have eq:=congrFun xyz i.castSucc;fin_cases i <;> exact (zero_add _).symm.trans eq
  have ptarget : physicalPoint t x=f.point:=by rw [pole_paired_restores g pd.ne'];exact congrArg (fun y=>(g.frame y).point) lab
  have P : (![0,0,h]:V)+sliceMap (δ • planar 1 0 x)=f.chart.base.coords:=xyz.trans (g.mark _).symm
  obtain ⟨a,b⟩:=pole_paired_densities g H pd h k f.point x
  have dens : h*(Real.exp (x 0))^2≠0:=mul_ne_zero nh (pow_ne_zero _ (Real.exp_pos _).ne')
  have nonzero (A : Generator 1) (T : OrbitSection) (den : (properOrbitReading A T x).density x≠0) : A.field (physicalPoint T x)≠0:=by
    have vel : (properOrbitReading A T x).velocity x≠0:=by intro v;apply den;simp [OrbitSection.density,v,dot]
    rw [proper_reading_velocity] at vel;exact vel
  have mat : Y.field f.chart.base.coords≠0:=base ▸ nonzero Y s (a ▸ dens)
  have tar : c.spatial.field f.point≠0:=ptarget ▸ nonzero _ t (b ▸ dens)
  have df : DifferentiableAt ℝ F (δ • planar 1 0 x):=pole_horizontal_phase_differentiable _ _ _ _ _
    (P.symm ▸ (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)) (P.symm ▸ mat) (P.symm ▸ tar)
  have germ:=pole_zoom_cartesian_germ g pd h k x
  dsimp only at germ
  rw [lab] at germ
  have scaled : (fun y=>δ⁻¹ • poleDevelopedCartesian g (poleZoomLabel δ h k (sliceMap y))) =ᶠ[𝓝 x]
      fun y=>δ⁻¹ • F (δ • planar 1 0 y):=germ.mono fun y hy=>congrArg (fun v : Phase.P=>δ⁻¹ • v) hy
  rw [scaled.fderiv_eq] at bound
  refine ⟨xy ▸ df,?_⟩
  change ‖fderiv ℝ F (poleShellPlanarPoint z)‖≤4*B
  rw [←xy];exact pole_cartesian_derivative_bound F pd θ B df bound

end
end Ericksen.Plane.Dilation
