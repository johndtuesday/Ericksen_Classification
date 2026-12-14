import Ericksen.FarCircleThreshold

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame

private theorem realized_circle_regular (d : V) (pos : ∀ i,0<d i) (c : CircleGeometry)
    (f : BasedFrame d) (ok : c.Realized f) (θ : ℝ)
    (h : 0<circleReciprocal f c.source c.target c.axisPoint c.radius θ 0) :
    ContDiffAt ℝ 2 (circleReciprocal f c.source c.target c.axisPoint c.radius θ) 0 := by
  obtain ⟨p,rfl,extra⟩:=realized_speed_bounds d pos c
  exact circle_reciprocal_regular p f (extra f ok) θ h

/-- One absolute bracket bound works for every coherent measured circle
at every sufficiently large dilation, uniformly in axial label and angle. -/
theorem far_closed_circle_bound (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) (ss : c.source.spin≠0) :
    ∃ M : ℝ,0<M ∧ ∀ (r : ℝ) (pr : 0<r),M≤r → ∀ a : CircleReadings d (farCircle c r pr),∀ x,a.bracket x<M := by
  obtain ⟨L,pl,test⟩:=far_circle_threshold d iso pos inj c ss 0
  obtain ⟨M,pm,large⟩:=far_circle_threshold d iso pos inj c ss (Real.sqrt L)
  refine ⟨max L M,lt_of_lt_of_le pl (le_max_left ..),?_⟩
  intro r pr hr a
  have rows (x) (hx : L≤a.bracket x) :
      ContDiffAt ℝ 2 (fun u => a.reciprocal (x+u)) 0 ∧
      (a.reciprocal x)^2≤a.bracket x ∧
      (deriv (fun u => a.reciprocal (x+u)) 0=0 → 0<deriv (deriv (fun u => a.reciprocal (x+u))) 0) := by
    obtain ⟨f,ok,θ,b,germ⟩:=a.measured x
    let F:=circleReciprocal f (scaledScrew c.source r) (scaledScrew c.target r) (r⁻¹ • c.axisPoint) c.radius θ
    have eq : a.reciprocal x=F 0:=by simpa only [add_zero] using germ.self_of_nhds
    obtain ⟨p,_,floor,sign⟩:=test r pr ((le_max_left ..).trans hr) f ok θ (b ▸ hx)
    have smooth:=realized_circle_regular d pos (farCircle c r pr) f ok θ p
    have low : 1≤a.bracket x/(F 0)^2:=by simpa only [b,div_eq_mul_inv,inv_pow] using floor
    have le:=(le_div_iff₀ (sq_pos_of_pos p)).mp low
    exact ⟨smooth.congr_of_eventuallyEq germ,by simpa only [eq,one_mul] using le,
      fun critical => germ.deriv.deriv_eq.symm ▸ sign (germ.deriv_eq ▸ critical)⟩
  have bound:=periodic_high_set_maximum a.bracket a.reciprocal a.period L a.positive a.repeatReadings a.continuousBracket
    (fun x hx => (rows x hx).1) (fun x eq => Real.le_sqrt_of_sq_le (eq ▸ (rows x eq.ge).2.1))
    (fun x hx => (rows x hx.le).2.2)
  intro x
  apply lt_of_not_ge
  intro hi
  obtain ⟨f,ok,θ,b,germ⟩:=a.measured x
  have h:=(large r pr ((le_max_right ..).trans hr) f ok θ (b ▸ (le_max_right L M).trans hi)).1
  have eq : a.reciprocal x=circleReciprocal f (scaledScrew c.source r) (scaledScrew c.target r) (r⁻¹ • c.axisPoint) c.radius θ 0:=by
    simpa only [add_zero] using germ.self_of_nhds
  exact (not_lt_of_ge (bound x ((le_max_left L M).trans hi))) (eq.symm ▸ h)

end
end Ericksen.Plane.ScrewExterior
