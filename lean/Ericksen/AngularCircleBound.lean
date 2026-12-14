import Ericksen.PhysicalSpeedBounds

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Cartesian Phase Frame

/-- The fixed positive spectrum, fixed physical generators and off-axis target
band provide speed bounds for both rulers, common to every realized frame.
The measured forward differential transports the source velocity at the mark. -/
theorem realized_speed_bounds (d : Vec 3) (pos : ∀ i,0<d i) (c : CircleGeometry) :
    ∃ p : CircleData,p.toCircleGeometry=c ∧ ∀ f : BasedFrame d,c.Realized f → p.Admissible f := by
  obtain ⟨a,b,pa,band⟩:=angular_band_speed_bounds c.target c.axisPoint c.spin c.axis c.minRadius c.maxRadius c.minRadius_pos c.order
  obtain ⟨k,pk,sv⟩:=spectral_speed_bounds d pos
  let p : CircleData:=⟨c,min a (a/k),max b (k*b),lt_min pa (div_pos pa pk)⟩
  refine ⟨p,rfl,?_⟩
  intro f h
  let x:=inverseCoord f.chart f.point
  let A:=gradient f.chart.place x
  have base : x=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have transport : A.mulVec (c.source.field x)=c.target.field f.point:=by
    change (jac (placed f.chart) x).mulVec (c.source.field x)=_
    rw [mat_action,base]; exact h.push.self_of_nhds
  have spec:=f.frame.self_of_nhds
  obtain ⟨upper,lower⟩:=sv A (f.axes f.point) spec.2.1 spec.2.2.1 (c.source.field x)
  rw [transport] at upper lower
  have target:=band f.point h.radial
  have low : a/k≤‖c.source.field x‖:=by
    rw [div_le_iff₀ pk,mul_comm]; exact target.1.trans upper
  exact ⟨h,⟨(min_le_right ..).trans low,lower.trans ((mul_le_mul_of_nonneg_left target.2 pk.le).trans (le_max_right ..))⟩,
    (min_le_left ..).trans target.1,target.2.trans (le_max_left ..)⟩

/-- For fixed positive simple spectrum with isolated brackets, prescribed
Killing generators, target radial band, radius and force slopes, all realized
circle marks obey one physical H.5.1 threshold. Both speed bounds are derived. -/
theorem angular_circle_threshold (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (H : ℝ) :
    ∃ L : ℝ,0<L ∧ ∀ f : BasedFrame d,c.Realized f → ∀ θ : ℝ,L≤‖brackets f.state‖ →
      let F:=circleReciprocal f c.source c.target c.axisPoint c.radius θ
      H<F 0 ∧ 0<(F 0)⁻¹ ∧ 1≤‖brackets f.state‖*(F 0)⁻¹^2 ∧
        (deriv F 0=0 → 0<deriv (deriv F) 0) := by
  obtain ⟨p,rfl,extra⟩:=realized_speed_bounds d pos c
  obtain ⟨L,pl,law⟩:=uniform_circle_threshold d iso pos inj p H
  exact ⟨L,pl,fun f ok => law f (extra f ok)⟩

/-- The H.5.1 uniform bracket bound for all coherent circles of actual
compatible germs on the fixed target band. Neither a supplied speed interval
nor periodicity of a global deformation is needed. -/
theorem angular_closed_circle_bound (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) :
    ∃ M : ℝ,0<M ∧ ∀ a : CircleReadings d c,∀ x,a.bracket x<M := by
  obtain ⟨p,rfl,extra⟩:=realized_speed_bounds d pos c
  obtain ⟨M,pm,test⟩:=closed_circle_bracket_bound d iso pos inj p
  refine ⟨M,pm,fun a => test ⟨a.bracket,a.reciprocal,a.period,a.positive,a.repeatReadings,a.continuousBracket,?_⟩⟩
  intro x
  obtain ⟨f,ok,θ,b,germ⟩:=a.measured x
  exact ⟨f,extra f ok,θ,b,germ⟩

end
end Ericksen.Plane
