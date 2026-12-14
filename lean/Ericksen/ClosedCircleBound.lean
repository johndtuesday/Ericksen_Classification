import Ericksen.CircleRegularity
import Ericksen.PeriodicCircleMaximum

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Scalar data on a closed circle carried by actual compatible chart germs.
Only the two measured scalars have a common period. Each germ reads the
reciprocal in the same local arclength parameter and gives the bracket norm
at its mark. No global periodic deformation is part of this input. -/
structure CircleReadings (d : Vec 3) (c : CircleGeometry)
    (eligible : BasedFrame d → Prop := c.Realized) where
  bracket : ℝ → ℝ
  reciprocal : ℝ → ℝ
  period : ℝ
  positive : 0<period
  repeatReadings : Function.Periodic (fun x => (bracket x,reciprocal x)) period
  continuousBracket : Continuous bracket
  measured : ∀ x,∃ f : BasedFrame d,eligible f ∧ ∃ θ : ℝ,bracket x=‖brackets f.state‖ ∧
    (fun u => reciprocal (x+u)) =ᶠ[𝓝 0] circleReciprocal f c.source c.target c.axisPoint c.radius θ

/-- One upper bracket bound for every closed circle carrying coherent scalar
readings of actual admissible physical germs with the fixed data. The
constant precedes the choice of readings, period, and mark. Local reciprocal
regularity on the compact high set follows from actual chart regularity. -/
theorem closed_circle_bracket_bound (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleData) :
    ∃ M : ℝ,0<M ∧ ∀ a : CircleReadings d c.toCircleGeometry c.Admissible,∀ x,a.bracket x<M := by
  obtain ⟨L,pl,test⟩:=uniform_circle_threshold d iso pos inj c 0
  obtain ⟨M,pm,large⟩:=uniform_circle_threshold d iso pos inj c (Real.sqrt L)
  refine ⟨max L M,lt_of_lt_of_le pl (le_max_left ..),?_⟩
  intro a
  have rows (x) (hx : L≤a.bracket x) :
      ContDiffAt ℝ 2 (fun u => a.reciprocal (x+u)) 0 ∧
      (a.reciprocal x)^2≤a.bracket x ∧
      (deriv (fun u => a.reciprocal (x+u)) 0=0 → 0<deriv (deriv (fun u => a.reciprocal (x+u))) 0) := by
    obtain ⟨f,ok,θ,b,germ⟩:=a.measured x
    let F:=circleReciprocal f c.source c.target c.axisPoint c.radius θ
    have eq : a.reciprocal x=F 0:=by simpa only [add_zero] using germ.self_of_nhds
    obtain ⟨p,_,floor,sign⟩:=test f ok θ (b ▸ hx)
    have smooth:=circle_reciprocal_regular c f ok θ p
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
  have h:=(large f ok θ (b ▸ (le_max_right L M).trans hi)).1
  have eq : a.reciprocal x=circleReciprocal f c.source c.target c.axisPoint c.radius θ 0:=by
    simpa only [add_zero] using germ.self_of_nhds
  exact (not_lt_of_ge (bound x ((le_max_left L M).trans hi))) (eq.symm ▸ h)

end
end Ericksen.Plane
