import Ericksen.KillingPressure
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

private lemma eval_analytic {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E → (F →L[ℝ] G)} {x : E} (h : AnalyticAt ℝ a x) (v : F) :
    AnalyticAt ℝ (fun y => a y v) x :=
  ((ContinuousLinearMap.apply ℝ G v).analyticAt (a x)).comp h

def forceForm (T : V → Mat) (y : V) : V →L[ℝ] ℝ :=
  ∑ i, divergence T y i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

theorem forceForm_eval (T : V → Mat) (y v : V) : forceForm T y v=dot (divergence T y) v := by
  simp [forceForm,dot,ContinuousLinearMap.sum_apply]

theorem pressure_iff_primitive (T : V → Mat) (p : V → ℝ) (x : V) :
    pressureBalances T p x ↔ ∀ᶠ y in 𝓝 x, HasFDerivAt p (forceForm T y) y := by
  constructor
  · intro h
    filter_upwards [pressure_reads_force h] with y b
    apply b.1.hasFDerivAt.congr_fderiv
    ext v; rw [b.2,forceForm_eval]
  · intro h
    filter_upwards [h] with y b
    refine ⟨b.differentiableAt,fun i => ?_⟩
    rw [b.fderiv,forceForm_eval]; simp [dot,basisVector]

/-- Closedness of an analytic one-form propagates on a connected open
domain from one primitive germ. Each point then admits a local primitive. -/
theorem analytic_local_primitives {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    {F : V → (V →L[ℝ] ℝ)} (an : AnalyticOnNhd ℝ F U) {x : V} (hx : x∈U)
    {p : V → ℝ} (base : ∀ᶠ y in 𝓝 x, HasFDerivAt p (F y) y) :
    ∀ z∈U, ∃ q : V → ℝ, ∀ᶠ y in 𝓝 z, HasFDerivAt q (F y) y := by
  have a (v w : V) : AnalyticOnNhd ℝ (fun y => fderiv ℝ F y v w) U := by
    intro y hy
    exact eval_analytic (eval_analytic (an y hy).fderiv v) w
  have closed (v w : V) : EqOn (fun y => fderiv ℝ F y v w) (fun y => fderiv ℝ F y w v) U := by
    apply (a v w).eqOn_of_preconnected_of_eventuallyEq (a w v) conn hx
    filter_upwards [op.mem_nhds hx,eventually_eventually_nhds.mpr base] with y hy hp
    exact symmetric_of_pressure (an y hy).contDiffAt hp v w
  intro z hz; apply pressure_of_closed_form
  filter_upwards [op.mem_nhds hz] with y hy
  exact ⟨(an y hy).contDiffAt,fun v w => closed v w hy⟩

private lemma analytic_partial {f : V → ℝ} {y : V} (h : AnalyticAt ℝ f y) (i : Fin 3) :
    AnalyticAt ℝ (partialD i f) y :=
  ((ContinuousLinearMap.apply ℝ ℝ (basisVector i : V)).analyticAt _).comp h.fderiv

theorem analytic_metric_force {f : V → V} {y : V} (h : AnalyticAt ℝ f y) (k : Fin 3) :
    AnalyticAt ℝ (fun z => divergence (pullMetric f) z k) y := by
  have J (a i) := analytic_partial (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) a).analyticAt _).comp h) i
  have M (i j : Fin 3) : AnalyticAt ℝ (fun z => pullMetric f z i j) y :=
    Finset.univ.analyticAt_sum fun a _ => (J a i).mul (J a j)
  exact Finset.univ.analyticAt_sum (fun j _ => analytic_partial (M k j) j)

theorem analytic_force_form {f : V → V} {x : V} (a : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (forceForm (pullMetric f)) x :=
  Finset.univ.analyticAt_sum (fun i _ => (analytic_metric_force a i).smul analyticAt_const)

theorem analytic_force_slope {f : V → V} {x : V} (a : AnalyticAt ℝ f x) (g : Generator 0) :
    AnalyticAt ℝ (forceSlope f g) x := by
  have ag : AnalyticAt ℝ g.field x := by
    have eq : g.field=fun z => g.rotation z+g.translation := by funext z; simp [Generator.field]
    rw [eq]; exact (g.rotation.analyticAt x).add (analyticAt_const (v := g.translation))
  exact Finset.univ.analyticAt_sum (fun i _ => (analytic_metric_force a i).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) i).analyticAt _).comp ag))

/-- One base equilibrium and one infinitesimal Killing germ suffice on
each connected analytic domain. The global object is the force slope.
The pressure potential is constructed on a neighborhood of each point. -/
theorem pressure_on_analytic_domain {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (g h : Generator 0) (f : V → V) (a : AnalyticOnNhd ℝ f U) {x : V} (hx : x∈U)
    (push : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (g.field y)=h.field (f y))
    {p : V → ℝ} (bal : pressureBalances (pullMetric f) p x) :
    EqOn (forceSlope f g) (fun _ => forceSlope f g x) U ∧
    ∀ y∈U, ∃ q : V → ℝ, pressureBalances (pullMetric f) q y ∧
      ∀ᶠ z in 𝓝 y, fderiv ℝ q z (g.field z)=forceSlope f g x := by
  have law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y (g.field y)=h.field (f y) := (show ∀ᶠ y in 𝓝 x, y∈U from op.mem_nhds hx).and push |>.mono fun y he => ⟨(a y he.1).differentiableAt,he.2⟩
  have eq := (show AnalyticOnNhd ℝ (forceSlope f g) U from fun y hy => analytic_force_slope (a y hy) g)
    |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hx (forceSlope_germ g h f (a x hx).contDiffAt law bal)
  refine ⟨eq,fun y hy => ?_⟩
  obtain ⟨q,dq⟩ := analytic_local_primitives op conn (fun z hz => analytic_force_form (a z hz)) hx
    ((pressure_iff_primitive _ _ _).mp bal) y hy
  refine ⟨q,(pressure_iff_primitive _ _ _).mpr dq,?_⟩
  filter_upwards [op.mem_nhds hy,dq] with z hz dz
  rw [dz.fderiv,forceForm_eval]; exact eq hz

end
end Ericksen.Phase
