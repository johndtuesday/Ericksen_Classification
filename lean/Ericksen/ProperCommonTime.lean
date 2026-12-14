import Ericksen.ProperZoomPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- At any noncentral spatial point the actual time is differentiable,
including the linear zero-scale chart. -/
theorem proper_time_regular (ε : ℝ) (p x : V) (hp : p≠0) (hx : p+ε • x≠0) :
    DifferentiableAt ℝ (properLogTime ε p) x := by
  by_contra h
  have v:=proper_log_time_differential ε p x (p+ε • x) hp hx
  have nz : dot (p+ε • x) (p+ε • x)≠0:=fun e=>hx (dotProduct_self_eq_zero.mp e)
  rw [fderiv_zero_of_not_differentiableAt h,div_self nz] at v
  exact zero_ne_one v

/-- In the target box use the chosen material time composed with the
normalized inverse. It differentiates to one on the spatial generator;
the two conformal rulers can therefore use the very same time. -/
theorem proper_common_time {d box} {f : BasedFrame d} (a : AnalyticRulerExtension box f)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : brackets f.state≠0)
    (Y D : Generator 1) (q : V) (cen : Y.field q=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (p : V) (mark : p=inverseCoord f.chart f.point-q) (hp : p≠0) (y : V) (hy : y∈box.domain)
    (moving : p+f.scale • inverseProjection (a.map y)≠0) :
    let Z:=inverseProjection ∘ a.map
    DifferentiableAt ℝ (properLogTime f.scale p ∘ Z) y ∧
    fderiv ℝ (properLogTime f.scale p ∘ Z) y (D.field f.point+f.scale • properIncrement D y)=1 := by
  have dz:=inverseProjection.hasFDerivAt.comp y (derivative_of_spatialLaw (a.law pos inj nz y hy))
  have dt:=proper_time_regular f.scale p _ hp moving
  have matchY:=proper_zoom_on a pos inj nz Y D push y hy
  have pt : Y.field (inverseCoord f.chart f.point)=properIncrement Y p:=by rw [mark];exact proper_center_increment _ _ _ cen
  rw [pt,←(properIncrement Y).map_smul f.scale (inverseProjection (a.map y)),←(properIncrement Y).map_add] at matchY
  refine ⟨dt.comp y dz.differentiableAt,?_⟩
  rw [(dt.hasFDerivAt.comp y dz).fderiv]
  exact (congrArg (fderiv ℝ (properLogTime f.scale p) (inverseProjection (a.map y))) matchY).trans
    (proper_log_time_unit Y f.scale p _ hp moving)

/-- The three-dimensional conformal volume density makes the normalized
proper generator divergence-free. This holds for its actual affine
velocity and the chosen log time at every regular based position. -/
theorem proper_weighted_orbit_incompressible (Y : Generator 1) (ε : ℝ) (p x : V)
    (hp : p≠0) (hx : p+ε • x≠0) :
    vectorDiv (fun z=>properVolumeWeight ε (properLogTime ε p) z • properIncrement Y (p+ε • z)) x=0 := by
  let W:=fun z=>properIncrement Y (p+ε • z)
  have d:= (properIncrement Y).hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul ε).const_add p)
  have div : vectorDiv W x=3*ε:=by
    let A : Generator 1:=⟨0,Y.rotation,Y.skew⟩
    have eq (z : V) : A.field z=properIncrement Y z:=by simp [A,Generator.field,properIncrement]
    have h:=proper_stress_divergence (fun _=>1) A (p+ε • x) (fun _ _=>differentiableAt_const _)
      (Eventually.of_forall fun _ i j=>by simp [one_apply,eq_comm])
    have v : vectorDiv A.field (p+ε • x)=3:=by simpa [divergence,dot,Matrix.trace,Fin.sum_univ_three] using h
    have m:=proper_zoom_div A.field p x ε (similarity_field_derivative A _).differentiableAt
    simp_rw [eq] at v m
    change vectorDiv (fun z=>properIncrement Y (p+ε • z)) x=3*ε
    rw [m,v,mul_comm]
  rw [proper_weighted_divergence W _ _ _ d.differentiableAt (proper_time_regular ε p x hp hx),div]
  change _*(3*ε-3*ε*fderiv ℝ (properLogTime ε p) x (properIncrement Y (p+ε • x)))=0
  rw [proper_log_time_unit Y ε p x hp hx];ring

end
end Ericksen.Plane.Dilation
