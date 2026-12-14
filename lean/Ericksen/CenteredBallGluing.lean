import Ericksen.InversePatchEquilibrium

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Two based analytic developments agree throughout the lens of their two
physical target balls once they agree as germs at one point of the lens. -/
theorem agreement_on_ball_overlap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : V → E} {a b : V} {r s : ℝ} (af : AnalyticOnNhd ℝ f (ball a r))
    (ah : AnalyticOnNhd ℝ h (ball b s)) {x : V} (xa : x∈ball a r) (xb : x∈ball b s)
    (eq : f =ᶠ[𝓝 x] h) : EqOn f h (ball a r ∩ ball b s) :=
  (af.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (ah.mono inter_subset_right)
    ((convex_ball a r).inter (convex_ball b s)).isPreconnected (show x∈_ from ⟨xa,xb⟩) eq

/-- Uniform collar gluing. Each center has an analytic development on the same
radius and agrees with a single prior field as a germ at its own center.
On any open collar with a continuous choice of center strictly within that radius,
evaluating the chosen development locally agrees with one fixed analytic patch.
No common lower bound on the sizes of the prior agreement germs is assumed. -/
theorem glue_centered_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C U : Set V} {r : ℝ} (pr : 0<r) (F : V → V → E) (old : V → E)
    (an : ∀ c∈C,AnalyticOnNhd ℝ (F c) (ball c r))
    (seed : ∀ c∈C,F c =ᶠ[𝓝 c] old) (op : IsOpen U) (π : V → V)
    (cont : ContinuousOn π U) (centers : MapsTo π U C) (tube : ∀ y∈U,y∈ball (π y) r) :
    let H := fun z => F (π z) z
    AnalyticOnNhd ℝ H U ∧ (∀ y∈U,H =ᶠ[𝓝 y] F (π y)) ∧
      ∀ y∈U,π y=y → H =ᶠ[𝓝 y] old := by
  let H := fun z => F (π z) z
  have localEq (y) (hy : y∈U) : H =ᶠ[𝓝 y] F (π y) := by
    let a := π y
    have ha : a∈C := centers hy
    have ct := cont.continuousAt (op.mem_nhds hy)
    have near := ct.tendsto.eventually (eventually_eventually_nhds.mpr (seed a ha))
    have neighbor := ct.tendsto.eventually (ball_mem_nhds a pr)
    filter_upwards [op.mem_nhds hy,near,neighbor,isOpen_ball.mem_nhds (tube y hy)] with z hz shared ab za
    let b := π z
    have hb : b∈C := centers hz
    change F a =ᶠ[𝓝 b] old at shared
    have eq : F a =ᶠ[𝓝 b] F b := shared.trans (seed b hb).symm
    exact (agreement_on_ball_overlap (an a ha) (an b hb) ab (mem_ball_self pr) eq ⟨za,tube _ hz⟩).symm
  refine ⟨fun y hy => ((an _ (centers hy)) y (tube _ hy)).congr (localEq y hy).symm,localEq,?_⟩
  intro y hy fix
  have same := localEq y hy
  rw [fix] at same
  exact same.trans (seed _ (fix ▸ centers hy))

end
end Ericksen.Plane
