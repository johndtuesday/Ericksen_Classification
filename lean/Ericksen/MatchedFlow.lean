import Ericksen.FlowSection

namespace Ericksen.Phase
open Set Filter Topology Matrix Metric Ericksen.Local Ericksen.Frame KillingFlow
noncomputable section

/-- Uniqueness of trajectories of the affine Killing field on any connected
open time interval. Their squared Euclidean separation has derivative zero. -/
theorem flow_unique (g : Generator 0) {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {a b : ℝ → V} (ha : ∀ r∈I, HasDerivAt a (g.field (a r)) r)
    (hb : ∀ r∈I, HasDerivAt b (g.field (b r)) r) {r₀ : ℝ} (h₀ : r₀∈I) (initial : a r₀=b r₀) :
    I.EqOn a b := by
  let w := fun r => a r-b r
  have d (r) (hr : r∈I) : HasDerivAt w (g.rotation (w r)) r := by
    convert (ha r hr).sub (hb r hr) using 1
    simp only [w,map_sub,Generator.field,zero_smul,zero_add]; abel
  have square (r) (hr : r∈I) : HasDerivAt (fun t => dot (w t) (w t)) 0 r := by
    have c (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (d r hr)
    have k := HasDerivAt.sum (u := Finset.univ) (fun i _ => (c i).mul (c i))
    convert k using 1
    change 0=∑ i, (_*_+_*_)
    simpa only [dot,Finset.sum_add_distrib] using (g.skew (w r) (w r)).symm
  intro r hr
  have eq := op.is_const_of_deriv_eq_zero conn (fun t ht => (square t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (square t ht).deriv) hr h₀
  have zero : dot (w r) (w r)=0 := eq.trans (by simp [w,initial,dot])
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero)

private def arc (s : OrbitSection) (p : P × ℝ) := act s.zoomGenerator p.2 (s.position p.1)

private lemma arc_continuous (s : OrbitSection) {x : P} (h : ContinuousAt s.position x) :
    ContinuousAt (arc s) (x,0) := by
  have et := (smooth s.zoomGenerator 1).continuous.comp (continuous_snd : Continuous (Prod.snd : P × ℝ → ℝ))
  have v : ContinuousAt (fun p : P × ℝ => (s.position p.1,(1:ℝ))) (x,0) :=
    (h.comp continuousAt_fst).prodMk continuousAt_const
  have evaluation : Continuous (fun a : (H →L[ℝ] H) × H => a.1 a.2) := continuous_fst.clm_apply continuous_snd
  exact (evaluation.continuousAt.comp (et.continuousAt.prodMk v)).fst

/-- Infinitesimal intertwining on a physical germ and agreement of the two
sections imply finite-time intertwining on a full neighborhood of the slice
point. The time interval is common to all labels in a smaller neighborhood. -/
theorem match_flow_charts (s t : OrbitSection) (f : V → V) {x : P}
    (dc : ContinuousAt s.position x) (section_eq : f ∘ s.position =ᶠ[𝓝 x] t.position)
    (push : ∀ᶠ y in 𝓝 (s.position x), DifferentiableAt ℝ f y ∧
      fderiv ℝ f y (s.zoomGenerator.field y)=t.zoomGenerator.field (f y)) :
    f ∘ s.flowChart =ᶠ[𝓝 (sliceMap x)] t.flowChart := by
  have base : arc s (x,0)=s.position x := act_zero _ _
  have tube := (show Tendsto (arc s) (𝓝 (x,0)) (𝓝 (s.position x)) from base ▸ (arc_continuous s dc).tendsto).eventually push
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp tube
  obtain ⟨r,hr,ballsub⟩ := Metric.mem_nhds_iff.mp hV
  let I := ball (0 : ℝ) r
  have zero : (0 : ℝ)∈I := mem_ball_self hr
  have pair (p : P) (hp : p∈U) (eq : f (s.position p)=t.position p) :
      I.EqOn (fun k => f (arc s (p,k))) (fun k => arc t (p,k)) := by
    apply flow_unique t.zoomGenerator isOpen_ball (convex_ball _ _).isPreconnected (r₀ := 0) (h₀ := zero)
    · intro k hk
      obtain ⟨df,law⟩ := sub (show (p,k)∈U ×ˢ V from ⟨hp,ballsub hk⟩)
      exact law ▸ df.hasFDerivAt.comp_hasDerivAt k (act_time s.zoomGenerator k (s.position p))
    · intro k _; exact act_time t.zoomGenerator k (t.position p)
    · simpa only [arc,act_zero] using eq
  have proj : Tendsto orbitProjection (𝓝 (sliceMap x)) (𝓝 x) := by
    simpa only [labels_slice] using (orbitProjection.continuous.continuousAt (x := sliceMap x)).tendsto
  have time : Tendsto (fun z : Ericksen.Local.V => z 2) (𝓝 (sliceMap x)) (𝓝 0) :=
    (continuous_apply 2).continuousAt
  filter_upwards [proj.eventually hU,proj.eventually section_eq,time.eventually (isOpen_ball.mem_nhds zero)] with z hz he ht
  exact pair _ hz he ht

end
end Ericksen.Phase
