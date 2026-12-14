import Ericksen.ProperFreeDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent
private theorem pair_limit {u v : ℕ → V} {a b : V} (h : Tendsto u atTop (𝓝 a)) (k : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n=>dot (u n) (v n)) atTop (𝓝 (dot a b)) :=
  tendsto_finset_sum _ fun j _=>(tendsto_pi_nhds.mp h j).mul (tendsto_pi_nhds.mp k j)

/-- The actual proper velocity at every finite section label converges to
the same nonzero translation whenever the zoom and marked velocities converge. -/
theorem proper_velocity_converges {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0)) {x} (hx : x∈c.patch) :
    Tendsto (fun n=>(properOrbitReading Y (s n) x).velocity x) atTop (𝓝 w.velocity) := by
  have inc:=(properIncrement Y).continuous.continuousAt.tendsto.comp (w.displacement_limit x hx)
  simpa [properOrbitReading,OrbitSection.velocity,Generator.field,properSectionVelocity] using base.add (small.smul inc)

/-- The horizontal metric of the actual finite proper generator converges
to the log-polar planar Gram matrix, including its conformal radial factor. -/
theorem proper_metric_converges {c s M L} (w : SectionDevelopment c s M L) (Y : Generator 1)
    (base : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (small : Tendsto (fun n=>(s n).scale) atTop (𝓝 0)) (nv : w.velocity≠0) {x} (hx : x∈c.patch) :
    Tendsto (fun n=>(properOrbitReading Y (s n) x).connection x) atTop (𝓝 0) ∧
    Tendsto (fun n=>(properOrbitReading Y (s n) x).metric x) atTop (𝓝 (Real.exp (2*x 0) • planeMetric w.factor M L)) := by
  let col := fun i => Real.exp (x 0) • planarColumn M L x i
  let f:=fun y=>w.plane (planar M L y-planar M L c.base)
  have d:=w.plane.hasFDerivAt.comp x ((Ericksen.Phase.planar_deriv M L x).1.hasFDerivAt.sub_const (planar M L c.base))
  have tan (i : Fin 2) : Tendsto (fun n=>(s n).tangent i x) atTop (𝓝 (w.plane (col i))):=by
    have df:=derivative_limit_of_jets isOpen_ball w.positions.lower.lower.lower w.displacement_limit hx
    have ev:=(ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp df
    change Tendsto _ _ (𝓝 (fderiv ℝ f x (basisVector i))) at ev
    have eq : fderiv ℝ f x (basisVector i)=w.plane (col i):=by
      rw [show fderiv ℝ f x=_ from d.fderiv,ContinuousLinearMap.comp_apply];exact congrArg w.plane ((Ericksen.Phase.planar_deriv M L x).2 i)
    rwa [eq] at ev
  have vel:=proper_velocity_converges w Y base small hx
  have u:=pair_limit vel vel
  have nz : dot w.velocity w.velocity≠0:=fun e=>nv (dotProduct_self_eq_zero.mp e)
  have mixed (i) : Tendsto (fun n => (properOrbitReading Y (s n) x).mixed i x) atTop (𝓝 0) := by
    simpa only [OrbitSection.mixed,w.normal] using pair_limit vel (tan i)
  have g (i j : Fin 2) : Tendsto (fun n => (properOrbitReading Y (s n) x).gramEntry i j x) atTop
      (𝓝 (w.factor*(col i 0*col j 0+col i 1*col j 1))) := by
    simpa only [OrbitSection.gramEntry,w.inner,zero_mul,zero_div,sub_zero,col] using
      (pair_limit (tan i) (tan j)).sub (((mixed i).mul (mixed j)).div u nz)
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_),tendsto_pi_nhds.mpr (fun i => ?_)⟩
  · simpa only [OrbitSection.connection,zero_div,Pi.zero_apply] using (mixed i).div u nz
  · have ex : Real.exp (2*x 0)=Real.exp (x 0)*Real.exp (x 0) := by rw [two_mul,Real.exp_add]
    have trig := Real.sin_sq_add_cos_sq (M*x 1+L*x 0)
    fin_cases i
    · convert g 0 0 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(w.factor*Real.exp (x 0)^2*(1+L^2))*trig
    · convert g 0 1 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(w.factor*Real.exp (x 0)^2*L*M)*trig
    · convert g 1 1 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(w.factor*Real.exp (x 0)^2*M^2)*trig

/-- The constant limiting pressure symbol, retaining the sign of the source
section area and the speed of the other ruler. -/
def spiralSymbol {c s M L} (w : SectionDevelopment c s M L) (v : V) : Sym :=
  fluxSymbol (M*planeArea w.plane w.velocity) (dot v v) (planeMetric w.factor M L)

/-- In either order of the rulers the Jacobian density cancels the
radial conformal factor in the inverse metric. The resulting principal
symbol is constant in the label. -/
theorem proper_symbol_converges {c s t M L A B} (w : SectionDevelopment c s M L) (h : SectionDevelopment c t A B)
    (Y D : Generator 1) (cu : Tendsto (fun n=>Y.field (s n).origin) atTop (𝓝 w.velocity))
    (cv : Tendsto (fun n=>D.field (t n).origin) atTop (𝓝 h.velocity))
    (es : Tendsto (fun n=>(s n).scale) atTop (𝓝 0)) (et : Tendsto (fun n=>(t n).scale) atTop (𝓝 0))
    (nv : w.velocity≠0) (nm : M≠0) {x} (hx : x∈c.patch) :
    Tendsto (fun n=>properRowSymbol (s n) (t n) Y D x) atTop (𝓝 (spiralSymbol w h.velocity)) := by
  have det : discr (planeMetric w.factor M L)=w.factor^2*M^2:=by simp [discr,planeMetric];ring
  have den : discr (planeMetric w.factor M L)≠0:=by rw [det];exact mul_ne_zero (pow_ne_zero _ w.positive.ne') (pow_ne_zero _ nm)
  have v:=proper_velocity_converges h D cv et hx
  exact flux_limit (Real.exp_ne_zero _) den (by simpa only [mul_assoc] using proper_density_limit w Y cu es hx)
    (pair_limit v v) (proper_metric_converges w Y cu es nv hx).2

end
end Ericksen.Plane.Dilation
