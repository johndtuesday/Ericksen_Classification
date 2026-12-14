import Ericksen.RotationLimitData
import Ericksen.RotationMarkScaling

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- The limiting Cartesian rulers give a local incompressible analytic
placement with the recovered ordered axes. Its own bracket and derivative
measurements equal all seventeen state entries at the marked origin. -/
theorem chart_of_rotation_rulers {d : V} (pos : ∀ i,0<d i) {T : V → RulerData} {r : ℝ}
    (pr : 0<r) (an : AnalyticOnNhd ℝ T (ball 0 r)) (law : ∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x)
    (finite : ∀ x∈ball 0 r,rotationRulerConstraints d (T x))
    (press : ∃ p q, pressureBalances (stateStrain d ∘ T) p 0 ∧
      pressureBalances ((fun X => (stateStrain d X).adjugate) ∘ T) q 0) :
    ∃ f : BasedFrame d, f.point=0 ∧ f.chart.base.coords=inverseProjection (T 0) ∧
      inverseCoord f.chart=inverseProjection ∘ T ∧ f.axes=stateAxes d ∘ T ∧
      f.state=(T 0).1 ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  let F := inverseProjection ∘ T
  have zero : (0:V)∈ball 0 r := mem_ball_self pr
  have invVol (x) (hx : x∈ball 0 r) : (jac F x).det=1 := by
    rw [←measured_inverse_matrix (law x hx)]; exact (finite x hx).1
  obtain ⟨c,mark,base,sub,inv,vol,der,forward⟩ := chart_of_analytic_inverse isOpen_ball F
    (fun x hx => (inverseProjection.analyticAt _).comp (an x hx)) invVol zero
  have mem := c.mapsTo _ c.hasBase
  have st : spatialB c =ᶠ[𝓝 (c.place c.base).coords] stateStrain d ∘ T := by
    filter_upwards [c.openTarget.mem_nhds mem] with x hx
    change gradient c.place (inverseCoord c x)*(gradient c.place (inverseCoord c x)).transpose=_
    rw [inv,der x hx]
    change _= (inverseMatrix d (T x)).adjugate*((inverseMatrix d (T x)).adjugate).transpose
    rw [measured_inverse_matrix (law x (sub hx))]
  have pair : ∀ᶠ x in 𝓝 (c.place c.base).coords,tracePair (spatialB c x)=tracePair (diagonal d) := by
    filter_upwards [st,c.openTarget.mem_nhds mem] with x eq hx
    have fits := finite x (sub hx)
    exact (congrArg tracePair (eq.trans fits.2.2.2.1)).trans (BlockStress.pair_conj _ _ fits.2.2.1)
  obtain ⟨p,q,pp,qq⟩ := press
  rw [←mark] at pp qq
  have inc := incompressible_of_fixed_pair_pressures c ⟨c.source,c.openSource,c.hasBase,Subset.rfl,vol⟩ pair
    (pressure_of_stress_germ st pp) (pressure_of_stress_germ (st.mono fun _ h => congrArg adjugate h) qq)
  let f : BasedFrame d := ⟨c,inc,stateAxes d ∘ T,by
    filter_upwards [st,c.openTarget.mem_nhds mem] with x ex hx
    have fits := finite x (sub hx)
    exact ⟨fits.2.1,fits.2.2.1,ex.trans fits.2.2.2.1,fun i j =>
      ((state_axes_analytic d i j _ trivial).comp (an x (sub hx))).contDiffAt⟩⟩
  have directors : eigenFrame d f.axes=(fun i y => (T y).2.1 i) := by
    funext i y j; exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos i)).ne'
  refine ⟨f,mark,base,inv,rfl,?_,forward⟩
  change state17 (eigenFrame d f.axes) (measured (eigenFrame d f.axes) d) f.point=_
  rw [directors,show f.point=0 from mark]
  apply ruler_measured_state (fun i => (pos i).ne')
  filter_upwards [ball_mem_nhds (0:V) pr] with x hx
  exact ⟨law x hx,(finite x hx).2.2.2.2⟩

/-- Every specified point in the closure of the joint image of actual
marked frames has an actual analytic incompressible germ with exactly its
seventeen state slots. The same sequence approaches the prescribed velocity.
Both local pressure fields are reconstructed from closed limiting forms. -/
theorem realized_rotation_closure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : P → BasedFrame d) (u : P → V) {z : Vec 17 × V}
    (hz : z∈closure (rotationReading (fun y => (g y).state) u '' {y | 0<y 0})) :
    ∃ (f : BasedFrame d) (y : ℕ → P) (T : V → RulerData) (r : ℝ),
      0<r ∧ (∀ n,0<y n 0) ∧
      Tendsto (fun n => rotationReading (fun q => (g q).state) u (y n)) atTop (𝓝 z) ∧
      f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=z.1 ∧ inverseCoord f.chart=inverseProjection ∘ T ∧
      f.axes=stateAxes d ∘ T ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
      AnalyticOnNhd ℝ T (ball 0 r) ∧ (∀ x∈ball 0 r,spatialLaw (cartesianRate d) T x) ∧
      ∀ w,Tendsto (fun n => cartesianWord w (radiusRulers (g (y n)) (y n 0)) 0) atTop
        (𝓝 (cartesianWord w T 0)) := by
  obtain ⟨y,hy,cv,b,state,_,_,center,lim⟩ := lift_rotation_closure pos inj g u hz
  let S := fun n => radiusRulers (g (y n)) (y n 0)
  have germs (n) := (radius_ruler_mark (g (y n)) (hy n) pos inj).2.2
  obtain ⟨r,pr,T,init,an,law,jets,pass⟩ := analytic_ruler_germ_of_limit d S lim germs
  have fits := radius_constraints_at_limit pos inj (g ∘ y) hy pass
  have finite (n) := radius_ruler_pressures (g (y n)) (hy n) pos inj
  have zero : (0:V)∈ball 0 r := mem_ball_self pr
  obtain ⟨p,pp⟩ := pressure_at_ruler_limit germs an law pass (fun i j => (strain_entries_analytic d i j).1)
    (fun n => let ⟨p,_,hp,_⟩ := finite n; ⟨p,hp⟩) zero
  obtain ⟨q,qq⟩ := pressure_at_ruler_limit germs an law pass (B:=fun X => (stateStrain d X).adjugate)
    (fun i j => (strain_entries_analytic d i j).2) (fun n => let ⟨_,q,_,hq⟩ := finite n; ⟨q,hq⟩) zero
  obtain ⟨f,at0,base,inv,axes,same,forward⟩ := chart_of_rotation_rulers pos pr an law fits ⟨p,q,pp,qq⟩
  rw [init] at base same
  exact ⟨f,y,T,r,pr,hy,cv,at0,base.trans center,same.trans state,inv,axes,forward,an,law,jets⟩

/-- For actual radius-indexed chart germs, tangency to a state-preserving
physical path supplies the normalized kernel equations. The speed and the
coherent circle comparison are required at each mark. -/
theorem physical_rotation_image {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (ω : ℝ) (g : P → BasedFrame d) (u : P → V)
    (speed : ∀ y : P,0<y 0 → squareSum (u y)=(y 0*ω)^2)
    (paths : ∀ y : P,0<y 0 → let f := g y; let e := eigenFrame d f.axes
      ∃ γ : ℝ → V, γ 0=f.point ∧ HasDerivAt γ (∑ i,u y i • e i f.point) 0 ∧
        state17 e (measured e d) ∘ γ =ᶠ[𝓝 0] fun _ => f.state)
    (circles : ∀ y : P,0<y 0 → ∃ (a : CircleReadings d c) (t : ℝ),
      a.bracket t=‖brackets (dilation (y 0) (g y).state)‖) :
    let K := closure (rotationReading (fun y => (g y).state) u '' {y | 0<y 0})
    IsCompact K ∧ ∀ z∈K,z∈rotationLevel d ω ∧ ∃ f : BasedFrame d,f.point=0 ∧
      f.chart.base.coords=0 ∧ f.state=z.1 ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  obtain ⟨comp,level⟩ := compact_normalized_rotation_image d c ω (fun y => (g y).state) u iso pos inj (by
    intro y hy
    obtain ⟨U,b,_,_,h⟩ := (g y).system pos inj
    obtain ⟨γ,at0,der,fixed⟩ := paths y hy
    have sq := speed y hy
    refine ⟨h.state_mem_scaled b,?_,orbit_mark_kernel h b (u y) at0 der fixed hy.ne',circles y hy⟩
    change (∑ j,(u y j/y 0)^2)=_
    simp_rw [div_pow]; rw [←Finset.sum_div,show (∑ j,(u y j)^2)=_ from sq,mul_pow]
    field_simp)
  refine ⟨comp,fun z hz => ⟨level hz,?_⟩⟩
  obtain ⟨f,_,_,_,_,_,_,at0,b,s,_,_,an,_⟩ := realized_rotation_closure pos inj g u hz
  exact ⟨f,at0,b,s,an⟩

end
end Ericksen.Plane
