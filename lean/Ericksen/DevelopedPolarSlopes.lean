import Ericksen.MarkedPolarShellControl

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The actual two pressure slopes are constant on the whole connected
log-cylinder. They are shared by all zooms, heights and winding numbers. -/
theorem pole_developed_slopes {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (Y D : Generator 1) (mat : ∀ x,∀ᶠ y in 𝓝 (g.frame x).chart.base.coords,
      fderiv ℝ (placed (g.frame x).chart) y (Y.field y)=D.field (placed (g.frame x).chart y)) :
    ∀ x,materialSlopePair (g.frame x) Y D=materialSlopePair (g.frame 0) Y D := by
  let F:=fun x=>materialSlopePair (g.frame x) Y D
  have loc : IsLocallyConstant F:=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr;intro p
    have near:=material_slope_neighborhood (g.frame p) Y D (mat p)
    rw [g.mark p] at near
    filter_upwards [(pole_log_position_analytic p).continuousAt.tendsto.eventually near,g.coherent p] with x hx he
    exact hx (g.frame x) (g.mark x) he
  exact fun x=>IsLocallyConstant.iff_is_const.mp loc x 0

/-- Both pressure laws with one pair of slopes hold in each actual chart
and in its local inverse, with their respective spectral traces. -/
theorem pole_developed_pressure_data {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (Y D : Generator 1) (mat : ∀ x,∀ᶠ y in 𝓝 (g.frame x).chart.base.coords,
      fderiv ℝ (placed (g.frame x).chart) y (Y.field y)=D.field (placed (g.frame x).chart y)) (x : V) :
    let f:=g.frame x
    let a:=materialSlopePair (g.frame 0) Y D
    (∀ᶠ y in 𝓝 f.chart.base.coords,properPressureData (placed f.chart) Y D a.1 (diagonal d).trace y) ∧
    ∀ᶠ y in 𝓝 f.point,properPressureData (inverseCoord f.chart) D Y a.2 (diagonal d).adjugate.trace y := by
  have eq:=pole_developed_slopes g Y D mat x
  exact proper_marked_pressure_data _ _ _ _ _ (mat x) (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end
end Ericksen.Plane.Dilation
