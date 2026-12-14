import Ericksen.PhysicalCircleTest

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Physical data held fixed across compatible based chart germs. The target
ruler rotates about the specified axis, possibly with pitch. -/
structure CircleGeometry where
  source : Generator 0
  target : Generator 0
  axisPoint : V
  spin : target.spin≠0
  axis : target.rotation (target.field axisPoint)=0
  minRadius : ℝ
  maxRadius : ℝ
  minRadius_pos : 0<minRadius
  order : minRadius≤maxRadius
  radius : ℝ
  radius_pos : 0<radius
  forwardSlope : ℝ
  inverseSlope : ℝ

/-- An intermediate form of the circle data with explicit lower and upper
Cartesian speed bounds on both original generators. -/
structure CircleData extends CircleGeometry where
  speedMin : ℝ
  speedMax : ℝ
  speed_pos : 0<speedMin

/-- The original marked frame lies on the radial band, satisfies the forward
generator-intertwining germ and has both prescribed physical force slopes. -/
structure CircleGeometry.Realized (c : CircleGeometry) {d} (f : BasedFrame d) : Prop where
  radial : orbitRadiusSq c.target c.axisPoint f.point∈Icc (c.minRadius^2) (c.maxRadius^2)
  push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (c.source.field x)=
    c.target.field (placed f.chart x)
  forward : forceSlope (placed f.chart) c.source f.chart.base.coords=c.forwardSlope
  inverse : forceSlope (inverseCoord f.chart) c.target f.point=c.inverseSlope

/-- Marked physical hypotheses with the intermediate two-sided speed estimates. -/
structure CircleData.Admissible (c : CircleData) {d} (f : BasedFrame d) : Prop
    extends c.toCircleGeometry.Realized f where
  speeds : ‖c.source.field (inverseCoord f.chart f.point)‖∈Icc c.speedMin c.speedMax ∧
    ‖c.target.field f.point‖∈Icc c.speedMin c.speedMax

/-- The H.5.1 pointwise threshold on fixed target-band data at a fixed positive
simple spectrum with isolated brackets. One threshold works for every actual
admissible germ and every circle angle. An arbitrary prescribed lower bound
on the intrinsic reciprocal is included. All derivatives are in physical arclength. -/
theorem uniform_circle_threshold (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleData) (H : ℝ) :
    ∃ L : ℝ,0<L ∧ ∀ (f : BasedFrame d),c.Admissible f → ∀ θ : ℝ,
      L≤‖brackets f.state‖ →
      let F:=circleReciprocal f c.source c.target c.axisPoint c.radius θ
      H<F 0 ∧ 0<(F 0)⁻¹ ∧ 1≤‖brackets f.state‖*(F 0)⁻¹^2 ∧
        (deriv F 0=0 → 0<deriv (deriv F) 0) := by
  classical
  let Good (f : BasedFrame d) (θ : ℝ):=
    let F:=circleReciprocal f c.source c.target c.axisPoint c.radius θ
    H<F 0 ∧ 0<(F 0)⁻¹ ∧ 1≤‖brackets f.state‖*(F 0)⁻¹^2 ∧
      (deriv F 0=0 → 0<deriv (deriv F) 0)
  by_contra fail
  have bad (n : ℕ) : ∃ f : BasedFrame d,c.Admissible f ∧ ∃ θ : ℝ,
      (n:ℝ)+1≤‖brackets f.state‖ ∧ ¬Good f θ:=by
    by_contra! all
    apply fail
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    intro f ok θ hi
    exact all f ok θ hi
  choose g ok θ big wrong using bad
  have nz n : brackets (g n).state≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(n:ℝ)+1) (big n))
  have high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop:=by
    apply tendsto_atTop_mono big
    exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  let band : AngularBand c.target (fun n => (g n).point):=
    ⟨c.axisPoint,c.spin,c.axis,c.minRadius,c.maxRadius,c.minRadius_pos,Eventually.of_forall (fun n => (ok n).radial),c.order⟩
  obtain ⟨ι,_,raw,amp,sign⟩:=intrinsic_circle_subsequence d iso pos inj g nz high c.source c.target
    c.speedMin c.speedMax c.speed_pos (fun n => (ok n).speeds) (fun n => (ok n).push) band
    c.forwardSlope c.inverseSlope (fun n => (ok n).forward) (fun n => (ok n).inverse) c.radius c.radius_pos θ
  let F n:=circleReciprocal (g (ι n)) c.source c.target c.axisPoint c.radius (θ (ι n))
  have goodAmplitude : ∀ᶠ n in atTop,H<F n 0 ∧ 0<(F n 0)⁻¹ ∧
      1≤‖brackets (g (ι n)).state‖*(F n 0)⁻¹^2:=by
    filter_upwards [raw.eventually_gt_atTop H,raw.eventually_gt_atTop 0,amp.eventually_ge_atTop 1] with n h p a
    exact ⟨h,inv_pos.mpr p,a⟩
  have violates : ∀ᶠ n in atTop,¬(deriv (F n) 0=0 → 0<deriv (deriv (F n)) 0):=
    goodAmplitude.mono fun n hn law => wrong (ι n) ⟨hn.1,hn.2.1,hn.2.2,law⟩
  have crit:=violates.mono (fun n h => Classical.byContradiction (fun ne => h (fun eq => (ne eq).elim)))
  exact ((sign crit).and violates).exists.elim (fun _ h => h.2 (fun _ => h.1))

end
end Ericksen.Plane
