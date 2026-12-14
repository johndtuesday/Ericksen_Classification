import Ericksen.BracketDevelopment
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Analytic.Uniqueness

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local
open scoped ContDiff

def cartesianWord : List (Fin 3) → (V → RulerData) → V → RulerData
  | [], S => S
  | i::w, S => fun x => fderiv ℝ (cartesianWord w S) x (basisVector i)

def rulerWord (d : Vec 3) : List (Fin 3) → RulerData → RulerData
  | [] => id
  | i::w => fun X => fderiv ℝ (rulerWord d w) X (cartesianRate d i X)

theorem rulerWord_analytic (d : Vec 3) (w : List (Fin 3)) : AnalyticOnNhd ℝ (rulerWord d w) univ := by
  induction w with
  | nil => exact fun _ _ => analyticAt_id
  | cons i w ih =>
    intro X _
    let ev := (ContinuousLinearMap.apply ℝ RulerData : RulerData →L[ℝ] (RulerData →L[ℝ] RulerData) →L[ℝ] RulerData)
    exact (ev.analyticAt_bilinear _).comp ((cartesianRate_analytic d i X trivial).prod (ih X trivial).fderiv)

theorem cartesianWord_germ {d S} {x : V} (law : ∀ᶠ y in 𝓝 x, spatialLaw (cartesianRate d) S y)
    (w : List (Fin 3)) : cartesianWord w S =ᶠ[𝓝 x] rulerWord d w ∘ S := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i w ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih,law] with y he h
    change fderiv ℝ (cartesianWord w S) y (basisVector i)=_
    change cartesianWord w S =ᶠ[𝓝 y] rulerWord d w ∘ S at he
    rw [he.fderiv_eq]; rw [fderiv_comp _ (rulerWord_analytic d w _ trivial).differentiableAt h.1]
    exact congrArg (fderiv ℝ (rulerWord d w) (S y)) (h.2 i)

theorem based_jets_limit {d} (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0) {a : RulerData}
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 a)) (w : List (Fin 3)) :
    Tendsto (fun n => cartesianWord w (g n).readings 0) atTop (𝓝 (rulerWord d w a)) := by
  apply ((rulerWord_analytic d w a trivial).continuousAt.tendsto.comp lim).congr
  intro n; exact ((cartesianWord_germ ((g n).scaled_cartesian_germ pos inj (nz n)) w).self_of_nhds).symm

def cartesianDifferential (d : Vec 3) (X : RulerData) : V →L[ℝ] RulerData :=
  ∑ i, (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).smulRight (cartesianRate d i X)

theorem cartesianDifferential_basis (d : Vec 3) (X : RulerData) (i : Fin 3) :
    cartesianDifferential d X (basisVector i)=cartesianRate d i X := by
  simp [cartesianDifferential,ContinuousLinearMap.sum_apply,basisVector,ite_smul]

private lemma differential_cont (d : Vec 3) : Continuous (cartesianDifferential d) := by
  apply continuous_finset_sum; intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ V RulerData (ContinuousLinearMap.proj i)).continuous).comp
    (continuous_iff_continuousAt.mpr (fun x => (cartesianRate_analytic d i x trivial).continuousAt))

theorem derivative_of_spatialLaw {d S} {x : V} (h : spatialLaw (cartesianRate d) S x) :
    HasFDerivAt S (cartesianDifferential d (S x)) x := by
  apply h.1.hasFDerivAt.congr_fderiv; apply ContinuousLinearMap.ext; intro v
  have sum : v=∑ i, v i • basisVector i := by ext j; simp [basisVector]
  calc fderiv ℝ S x v = ∑ i, v i • cartesianRate d i (S x) := by
         conv_lhs => rw [sum,map_sum]; simp only [map_smul,h.2]
       _ = cartesianDifferential d (S x) v := by simp [cartesianDifferential,ContinuousLinearMap.sum_apply]

/-- Analyticity of an extension on an already realized connected domain propagates
the full Cartesian system from an open physical germ. -/
theorem analytic_spatialLaw {d S} {U : Set V} (ana : AnalyticOnNhd ℝ S U) (conn : IsPreconnected U)
    {x} (hx : x∈U) (base : ∀ᶠ y in 𝓝 x, spatialLaw (cartesianRate d) S y) :
    ∀ y∈U, spatialLaw (cartesianRate d) S y := by
  intro y hy
  refine ⟨(ana y hy).differentiableAt,?_⟩; intro i
  have lhs : AnalyticOnNhd ℝ (fun y => fderiv ℝ S y (basisVector i)) U := fun y hy =>
    ((ContinuousLinearMap.apply ℝ RulerData (basisVector i:V)).analyticAt _).comp (ana y hy).fderiv
  have rhs : AnalyticOnNhd ℝ ((cartesianRate d i) ∘ S) U := fun y hy =>
    (cartesianRate_analytic d i _ trivial).comp (ana y hy)
  exact lhs.eqOn_of_preconnected_of_eventuallyEq rhs conn hx (base.mono (fun _ h => h.2 i)) hy

private theorem post_uniform {H : Type*} [PseudoMetricSpace H] (F : RulerData → H) (ct : Continuous F)
    {S : ℕ → V → RulerData} {T : V → RulerData} {U : Set V} (lim : TendstoUniformlyOn S T atTop U)
    {R : ℝ} (bs : ∀ n x, x∈U → ‖S n x‖≤R) (bt : ∀ x∈U, ‖T x‖≤R) :
    TendstoUniformlyOn (fun n => F ∘ S n) (F ∘ T) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff] at lim ⊢
  intro ε pe
  have uc := (isCompact_closedBall (0:RulerData) R).uniformContinuousOn_of_continuous ct.continuousOn
  obtain ⟨η,pη,g⟩ := Metric.uniformContinuousOn_iff.mp uc ε pe
  filter_upwards [lim η pη] with n hn x hx
  exact g _ (by simpa using bt x hx) _ (by simpa using bs n x hx) (hn x hx)

/-- On a bounded range, uniform convergence of solutions gives a solution limit and
uniform convergence of every finite ordered Cartesian derivative, on the same open set. -/
theorem smooth_ruler_limit {d : Vec 3} {S : ℕ → V → RulerData} {T : V → RulerData} {U : Set V}
    (op : IsOpen U) (lim : TendstoUniformlyOn S T atTop U)
    {R : ℝ} (bs : ∀ n x, x∈U → ‖S n x‖≤R) (bt : ∀ x∈U, ‖T x‖≤R)
    (eqs : ∀ n x, x∈U → spatialLaw (cartesianRate d) (S n) x) :
    (∀ x∈U, spatialLaw (cartesianRate d) T x) ∧
    ∀ w, TendstoUniformlyOn (fun n => cartesianWord w (S n)) (cartesianWord w T) atTop U := by
  have dl := post_uniform _ (differential_cont d) lim bs bt
  have dt (x) (hx : x∈U) : HasFDerivAt T (cartesianDifferential d (T x)) x :=
    hasFDerivAt_of_tendstoUniformlyOn op dl (fun n y hy => derivative_of_spatialLaw (eqs n y hy))
      (fun _ hy => lim.tendsto_at hy) hx
  have law (x) (hx : x∈U) : spatialLaw (cartesianRate d) T x :=
    ⟨(dt x hx).differentiableAt,fun i => by rw [(dt x hx).fderiv,cartesianDifferential_basis]⟩
  refine ⟨law,?_⟩; intro w
  have ct := continuous_iff_continuousAt.mpr (fun y => (rulerWord_analytic d w y trivial).continuousAt)
  have conv := post_uniform _ ct lim bs bt
  rw [Metric.tendstoUniformlyOn_iff] at conv ⊢
  intro ε pe; filter_upwards [conv ε pe] with n hn x hx
  have present {f : V → RulerData} (h : ∀ y∈U, spatialLaw (cartesianRate d) f y) :
      cartesianWord w f x=(rulerWord d w ∘ f) x :=
    (cartesianWord_germ (Filter.mem_of_superset (op.mem_nhds hx) h) w).self_of_nhds
  simpa only [present law,present (eqs n)] using hn x hx

end
end Ericksen.Frame
