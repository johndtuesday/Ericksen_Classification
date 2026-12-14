import Ericksen.RadialFirstExit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric
variable {E : Type*} [MetricSpace E]

/-- If the fixed point is the only forward trapped start on a compact invariant
set, every backward trapped orbit converges to it. Each backward cluster point
has its whole forward orbit in the same closed ball. -/
theorem backward_trap_convergence {K : Set E} (compact : IsCompact K) {F : ℝ × E → E}
    (cont : Continuous F) (add : ∀ s t x,F (s,F (t,x))=F (s+t,x))
    {o : E} {ρ : ℝ} (only : ∀ x∈K,(∀ t : ℝ,0≤t → dist (F (t,x)) o≤ρ) → x=o)
    {y : E} (inside : ∀ t,F (t,y)∈K) (past : ∀ t : ℝ,t≤0 → dist (F (t,y)) o≤ρ) :
    Tendsto (fun t => F (t,y)) atBot (𝓝 o) := by
  apply compact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall inside)
  intro x hx cluster
  apply only x hx
  intro s _
  let D := {v : E | dist (F (s,v)) o≤ρ}
  have ct : Continuous (fun v : E => F (s,v)) := cont.comp (continuous_const.prodMk continuous_id)
  have closed : IsClosed D := isClosed_le (ct.dist continuous_const) continuous_const
  apply (closed.closure_eq ▸ cluster.mem_closure_of_mem (s:=D) ?_ : x∈D)
  apply Filter.mem_map.mpr
  filter_upwards [eventually_le_atBot (-s)] with t ht
  change dist (F (s,F (t,y))) o≤ρ
  rw [add]; exact past _ (by linarith)

/-- The fixed mark is isolated in a compact invariant set if it is the only
forward trapped point in a ball and every orbit converging to it backwards
already starts there. No individual ray limit is assumed for the approaching starts. -/
theorem compact_radial_isolation {K : Set E} (compact : IsCompact K) {F : ℝ × E → E}
    (cont : Continuous F) (zero : ∀ x,F (0,x)=x) (add : ∀ s t x,F (s,F (t,x))=F (s+t,x))
    (inv : ∀ t,MapsTo (fun x => F (t,x)) K K) {o : E} (fixed : ∀ t,F (t,o)=o)
    {ρ : ℝ} (pr : 0<ρ) (only : ∀ x∈K,(∀ t : ℝ,0≤t → dist (F (t,x)) o≤ρ) → x=o)
    (inn : ∀ x∈K,Tendsto (fun t => F (t,x)) atBot (𝓝 o) → x=o) :
    o∉closure (K \ {o}) := by
  intro acc
  obtain ⟨x,hx,lim⟩ := mem_closure_iff_seq_limit.mp (isOpen_ball.closure_inter ⟨acc,mem_ball_self pr⟩)
  have hits (n : ℕ) : ∃ t : ℝ,0≤t ∧ dist (F (t,x n)) o=ρ ∧ ∀ s∈Icc 0 t,dist (F (s,x n)) o≤ρ := by
    have neg : ¬∀ t : ℝ,0≤t → dist (F (t,x n)) o≤ρ := fun h => (hx n).1.2 (only _ (hx n).1.1 h)
    push_neg at neg
    obtain ⟨T,pT,bad⟩ := neg
    have ct : Continuous (fun t : ℝ => F (t,x n)) := cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨t,ht,edge,pre⟩ := radial_first_sphere_hit ct (by rw [zero]; exact (hx n).2) pT bad.le
    refine ⟨t,ht.1,edge,fun s hs => ?_⟩
    rcases hs.2.lt_or_eq with lt|rfl
    · exact (pre s ⟨hs.1,lt⟩).le
    · exact edge.le
  choose τ pt edge past using hits
  obtain ⟨y,hy,bound,back⟩ := radial_exit_backward_limit compact cont add fixed pr lim pt
    (fun n => inv _ (hx n).1.1) edge past
  have eq := inn y hy (backward_trap_convergence compact cont add only (fun t => inv t hy) back)
  exact pr.ne (by simpa [eq] using bound)

end
end Ericksen.Plane.CylinderModes
