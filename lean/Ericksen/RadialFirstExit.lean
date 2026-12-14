import Ericksen.CutoffFlowEstimates
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Sequences

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric

variable {E : Type*} [MetricSpace E]

/-- An escaping continuous forward path starting inside the ball has a first
sphere hit. At every earlier nonnegative time it lies strictly inside. -/
theorem radial_first_sphere_hit {p : ℝ → E} (ct : Continuous p) {o : E} {ρ T : ℝ}
    (inside : dist (p 0) o<ρ) (pT : 0≤T) (escape : ρ≤dist (p T) o) :
    ∃ t∈Icc 0 T,dist (p t) o=ρ ∧ ∀ s∈Ico 0 t,dist (p s) o<ρ := by
  let f := fun t => dist (p t) o
  have cf : Continuous f := ct.dist continuous_const
  have hit (a : ℝ) (pa : 0≤a) (ha : ρ≤f a) : ∃ u∈Icc 0 a,f u=ρ :=
    intermediate_value_Icc pa cf.continuousOn ⟨inside.le,ha⟩
  have cp : IsCompact (Icc 0 T ∩ f ⁻¹' {ρ}) := isCompact_Icc.inter_right (isClosed_singleton.preimage cf)
  obtain ⟨v,hv,ev⟩ := hit T pT escape
  obtain ⟨t,least⟩ := cp.exists_isLeast ⟨v,hv,ev⟩
  refine ⟨t,least.1.1,least.1.2,?_⟩
  intro s hs
  by_contra! ge
  obtain ⟨u,hu,eu⟩ := hit s hs.1 ge
  have le := least.2 (show u∈Icc 0 T ∩ f ⁻¹' {ρ} from ⟨⟨hu.1,hu.2.trans (hs.2.le.trans least.1.1.2)⟩,eu⟩)
  exact (not_lt_of_ge le) (hu.2.trans_lt hs.2)

/-- Positive first-exit times diverge for initial points tending to a fixed
point of a jointly continuous flow. The compact time interval gives one
neighborhood of the fixed point for all the clocks on that interval. -/
theorem radial_exit_times_diverge {F : ℝ × E → E} (cont : Continuous F) {o : E}
    (fixed : ∀ t,F (t,o)=o) {ρ : ℝ} (pr : 0<ρ) {x : ℕ → E}
    (lim : Tendsto x atTop (𝓝 o)) {τ : ℕ → ℝ} (pt : ∀ n,0≤τ n)
    (edge : ∀ n,dist (F (τ n,x n)) o=ρ) : Tendsto τ atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro T
  let U := F ⁻¹' ball o ρ
  have sub : Icc 0 T ×ˢ ({o}:Set E) ⊆ U := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    have eq : y=o := hy
    simpa [U,eq,fixed] using pr
  obtain ⟨u,v,_,ov,inc,atO,all⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (isOpen_ball.preimage cont) sub
  filter_upwards [lim.eventually (ov.mem_nhds (atO (mem_singleton o)))] with n hn
  by_contra! early
  have bad : dist (F (τ n,x n)) o<ρ := all ⟨inc ⟨pt n,early.le⟩,hn⟩
  exact (lt_irrefl ρ) ((edge n) ▸ bad)

/-- From first exits of starts tending to a fixed mark, compactness supplies
a boundary point whose entire backward orbit stays in the closed ball.
The times may come from different radial trajectories. -/
theorem radial_exit_backward_limit {K : Set E} (compact : IsCompact K)
    {F : ℝ × E → E} (cont : Continuous F) (add : ∀ s t x,F (s,F (t,x))=F (s+t,x))
    {o : E} (fixed : ∀ t,F (t,o)=o) {ρ : ℝ} (pr : 0<ρ) {x : ℕ → E} (lim : Tendsto x atTop (𝓝 o))
    {τ : ℕ → ℝ} (pt : ∀ n,0≤τ n) (actual : ∀ n,F (τ n,x n)∈K)
    (edge : ∀ n,dist (F (τ n,x n)) o=ρ)
    (past : ∀ n s,s∈Icc 0 (τ n) → dist (F (s,x n)) o≤ρ) :
    ∃ y∈K,dist y o=ρ ∧ ∀ t : ℝ,t≤0 → dist (F (t,y)) o≤ρ := by
  obtain ⟨y,hy,φ,inc,cv⟩ := compact.tendsto_subseq actual
  have times := (radial_exit_times_diverge cont fixed pr lim pt edge).comp inc.tendsto_atTop
  refine ⟨y,hy,tendsto_nhds_unique (cv.dist tendsto_const_nhds)
    (tendsto_const_nhds.congr (fun n => (edge (φ n)).symm)),?_⟩
  intro t ht
  have ct : Continuous (fun x : E => F (t,x)) := cont.comp (continuous_const.prodMk continuous_id)
  have flow := (ct.tendsto y).comp cv
  apply le_of_tendsto (flow.dist (tendsto_const_nhds (x:=o)))
  filter_upwards [times.eventually (eventually_ge_atTop (-t))] with n hn
  change -t≤τ (φ n) at hn
  change dist (F (t,F (τ (φ n),x (φ n)))) o≤ρ
  rw [add]; exact past _ _ ⟨by linarith,by linarith⟩

end
end Ericksen.Plane.CylinderModes
