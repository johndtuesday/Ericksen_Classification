import Ericksen.RulerJets

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local
open scoped ContDiff

def RulerBox.domain {d} (b : RulerBox d) : Set V := ball 0 b.flow.time

/-- Existence of analytic continuation to the particular real ball is distinct
from existence of a uniformly defined radial endpoint map. -/
structure AnalyticRulerExtension {d} (b : RulerBox d) (g : BasedFrame d) where
  map : V → RulerData
  analytic : AnalyticOnNhd ℝ map b.domain
  agrees : map =ᶠ[𝓝 (0:V)] g.readings

theorem AnalyticRulerExtension.law {d} {b : RulerBox d} {g : BasedFrame d} (a : AnalyticRulerExtension b g)
    (pos : ∀ i, 0<d i) (inj : Function.Injective d) (nz : brackets g.state≠0) :
    ∀ x∈b.domain, spatialLaw (cartesianRate d) a.map x := by
  apply analytic_spatialLaw a.analytic (convex_ball _ _).isPreconnected (mem_ball_self b.flow.time_pos)
  filter_upwards [eventually_eventually_nhds.mpr a.agrees,g.scaled_cartesian_germ pos inj nz] with x eq h
  change a.map =ᶠ[𝓝 x] g.readings at eq
  exact ⟨h.1.congr_of_eventuallyEq eq,fun i => by rw [eq.fderiv_eq,eq.self_of_nhds]; exact h.2 i⟩

theorem AnalyticRulerExtension.eq_endpoint {d} {b : RulerBox d} {g : BasedFrame d} (a : AnalyticRulerExtension b g)
    (pos : ∀ i, 0<d i) (inj : Function.Injective d) (nz : brackets g.state≠0) :
    EqOn a.map (rayEndpoint b.flow g.initial) b.domain := by
  have z : a.map 0=g.initial := a.agrees.self_of_nhds
  have law := a.law pos inj nz
  intro x hx
  have size : ‖x‖<b.flow.time := by simpa [RulerBox.domain] using hx
  have seg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0+t • x∈b.domain := by
    rw [zero_add]; change dist _ 0<_; rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt size
  have reg (i) : ContDiff ℝ 1 (cartesianRate d i) :=
    contDiff_iff_contDiffAt.mpr (fun x => (cartesianRate_analytic d i x trivial).contDiffAt)
  have eq := rayEndpoint_agrees _ reg b.flow b.large (S := a.map) (y := 0)
    (z ▸ b.contains _ (g.initial_mem pos inj nz)) size.le seg (fun y hy => (law y hy).1) (fun y hy => (law y hy).2)
  simpa only [z,zero_add] using eq.symm

/-- A realized radial endpoint stays within a fixed norm bound throughout the common box. -/
theorem endpoint_bound {d} (b : RulerBox d) {a : RulerData} (ha : a∈basedData d) {x} (hx : x∈b.domain) :
    ‖rayEndpoint b.flow a x‖≤b.flow.speed*b.flow.time+b.bound := by
  have size : ‖x‖≤b.flow.time := (show ‖x‖<b.flow.time by simpa [RulerBox.domain] using hx).le
  let p : V × RulerData := (b.flow.time⁻¹ • x,a)
  have hp : ‖p‖≤b.bound := by
    rw [Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr b.flow.time_pos).le]
    refine ⟨?_,b.contains _ ha⟩
    exact (mul_le_mul_of_nonneg_left size (inv_pos.mpr b.flow.time_pos).le).trans
      ((inv_mul_cancel₀ b.flow.time_pos.ne') ▸ b.large)
  have dis := b.flow.displacement p hp b.flow.time ⟨b.flow.time_pos.le,le_rfl⟩
  have sum := dist_triangle (b.flow.path p b.flow.time) p 0
  rw [dist_zero_right,dist_zero_right] at sum
  exact (le_max_right _ _).trans (sum.trans (add_le_add dis hp))

/-- No uniform derivative estimates of the continuations are inputs. One convergent
subsequence of initial data controls every ordered derivative of both frames,
the state, and the inverse placement on the open common ball. -/
theorem realized_ruler_limit {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) :
    let T := rayEndpoint box.flow b
    T 0=b ∧ (∀ x∈box.domain, spatialLaw (cartesianRate d) T x) ∧
      ∀ w, TendstoUniformlyOn (fun n => cartesianWord w (a n).map) (cartesianWord w T) atTop box.domain := by
  have mem (n) := (g n).initial_mem pos inj (nz n)
  have eq (n) := (a n).eq_endpoint pos inj (nz n)
  have cv := (rayEndpoint_uniform_limit box.flow box.large (fun n => box.contains _ (mem n)) (box.contains _ hb) lim).mono
    (show box.domain⊆closedBall 0 box.flow.time from ball_subset_closedBall)
  have conv : TendstoUniformlyOn (fun n => (a n).map) (rayEndpoint box.flow b) atTop box.domain := by
    rw [Metric.tendstoUniformlyOn_iff] at cv ⊢; intro ε p
    filter_upwards [cv ε p] with n h x hx; rw [eq n hx]; exact h x hx
  have zero : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have at0 : Tendsto (fun n => (a n).map 0) atTop (𝓝 b) :=
    lim.congr (fun n => (a n).agrees.self_of_nhds.symm)
  refine ⟨tendsto_nhds_unique (conv.tendsto_at zero) at0,?_⟩
  exact smooth_ruler_limit isOpen_ball conv (fun n x hx => (eq n hx).symm ▸ endpoint_bound box (mem n) hx)
    (fun x hx => endpoint_bound box hb hx) (fun n => (a n).law pos inj (nz n))

end
end Ericksen.Frame
