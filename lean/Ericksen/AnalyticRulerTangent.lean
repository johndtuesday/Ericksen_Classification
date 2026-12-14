import Ericksen.UniformAnalyticGerms
import Ericksen.HighBracketTangent

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local

theorem solution_eq_radial {d} (box : RulerBox d) (S : V → RulerData) (mem : S 0∈basedData d)
    (law : ∀ x∈box.domain, spatialLaw (cartesianRate d) S x) :
    EqOn S (rayEndpoint box.flow (S 0)) box.domain := by
  intro x hx
  have size : ‖x‖<box.flow.time := by simpa [RulerBox.domain] using hx
  have seg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0+t • x∈box.domain := by
    rw [zero_add]; change dist _ 0<_; rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt size
  have reg (i) : ContDiff ℝ 1 (cartesianRate d i) :=
    contDiff_iff_contDiffAt.mpr (fun x => (cartesianRate_analytic d i x trivial).contDiffAt)
  have eq := rayEndpoint_agrees _ reg box.flow box.large (S := S) (y := 0) (box.contains _ mem)
    size.le seg (fun y hy => (law y hy).1) (fun y hy => (law y hy).2)
  simpa only [zero_add] using eq.symm

theorem analytic_radial_of_germ {d} (box : RulerBox d) {S f : V → RulerData} (mem : S 0∈basedData d)
    (near : ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) S x)
    (an : AnalyticOnNhd ℝ f box.domain) (ag : f =ᶠ[𝓝 0] S) :
    AnalyticOnNhd ℝ (rayEndpoint box.flow (S 0)) box.domain := by
  have zero : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have law := analytic_spatialLaw (d := d) an (convex_ball _ _).isPreconnected zero (by
    filter_upwards [eventually_eventually_nhds.mpr ag,near] with x e h
    change f =ᶠ[𝓝 x] S at e
    exact ⟨h.1.congr_of_eventuallyEq e,fun i => by rw [e.fderiv_eq,e.self_of_nhds]; exact h.2 i⟩)
  have z := ag.self_of_nhds
  have eq := solution_eq_radial box f (z ▸ mem) law
  intro x hx
  apply (an x hx).congr
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact z ▸ eq hy

theorem analytic_identity_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {d} (box : RulerBox d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (mem : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b))
    (P : RulerData → F) (reg : AnalyticOnNhd ℝ P univ) (k : F)
    (germ : ∀ n, ∀ᶠ x in 𝓝 (0:V), P ((g n).readings x)=k) :
    ∀ x∈box.domain, P (rayEndpoint box.flow b x)=k := by
  intro x hx
  have cv := (rayEndpoint_uniform_limit box.flow box.large
    (fun n => box.contains _ ((g n).initial_mem pos inj (nz n))) (box.contains _ mem) lim).tendsto_at
      (show x∈closedBall 0 box.flow.time from ball_subset_closedBall hx)
  have h (n) : P (rayEndpoint box.flow (g n).initial x)=k := by
    rw [← (a n).eq_endpoint pos inj (nz n) hx]
    apply (reg.comp (a n).analytic (mapsTo_univ _ _)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := k)) (convex_ball _ _).isPreconnected (mem_ball_self box.flow.time_pos) _ hx
    filter_upwards [(a n).agrees,germ n] with z ag eq
    exact (congrArg P ag).trans eq
  exact tendsto_nhds_unique ((reg _ trivial).continuousAt.tendsto.comp cv)
    (tendsto_const_nhds.congr (fun n => (h n).symm))

structure AnalyticTranslationTangent {d : Vec 3} (box : RulerBox d) (g : ℕ → BasedFrame d)
    (s t : Generator 0) where
  index : ℕ → ℕ
  increasing : StrictMono index
  base : RulerData
  normalized : base∈basedData d
  u : V
  v : V
  material_nonzero : u≠0
  spatial_nonzero : v≠0
  initial_limit : Tendsto (fun n => (g (index n)).initial) atTop (𝓝 base)
  material_limit : Tendsto (fun n => s.field (inverseCoord (g (index n)).chart (g (index n)).point)) atTop (𝓝 u)
  spatial_limit : Tendsto (fun n => t.field (g (index n)).point) atTop (𝓝 v)
  extension : ∀ n, AnalyticRulerExtension box (g (index n))
  base_jets : ∀ w, Tendsto (fun n => cartesianWord w (g (index n)).readings 0) atTop (𝓝 (rulerWord d w base))
  uniform : TendstoUniformlyOn (fun n => rayEndpoint box.flow (g (index n)).initial) (rayEndpoint box.flow base) atTop (closedBall 0 box.flow.time)
  at_zero : rayEndpoint box.flow base 0=base
  law : ∀ x∈box.domain, spatialLaw (cartesianRate d) (rayEndpoint box.flow base) x
  analytic : AnalyticOnNhd ℝ (rayEndpoint box.flow base) box.domain
  all_jets : ∀ w, TendstoUniformlyOn (fun n => cartesianWord w (extension n).map)
    (cartesianWord w (rayEndpoint box.flow base)) atTop box.domain
  translation : ∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ rayEndpoint box.flow base) x v=u
  nonaffine : ∀ x∈box.domain, ∀ L : V →L[ℝ] V, ∀ c : V,
    ¬ inverseProjection ∘ rayEndpoint box.flow base =ᶠ[𝓝 x] fun z => L z+c

theorem analytic_high_bracket_tangent (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d, ∀ g : ℕ → BasedFrame d,
    (∀ n, brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ), 0<ε →
    (∀ n, ‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)=
      t.field (Ericksen.Phase.placed (g n).chart x)) → Nonempty (AnalyticTranslationTangent box g s t) := by
  obtain ⟨box,ext⟩ := uniform_ruler_germs d iso
  refine ⟨box,?_⟩; intro g nz high s t ε B pe band law
  obtain ⟨φ,mono,b,mem,u,v,nu,nv,lim,lu,lv,jets,unif,cond⟩ :=
    (high_bracket_translation_tangent d iso pos inj).2 box g nz high s t ε B pe band law
  let T := rayEndpoint box.flow b
  have ex (n) : Nonempty (AnalyticRulerExtension box (g (φ n))) := by
    let f := g (φ n)
    obtain ⟨S,an,ag⟩ := ext f.readings (f.initial_mem pos inj (nz _)) (f.scaled_cartesian_germ pos inj (nz _))
    exact ⟨⟨S,an,ag⟩⟩
  let a := fun n => (ex n).some
  obtain ⟨z,alljets,tr,non⟩ := cond a
  obtain ⟨_,pde,_⟩ := realized_ruler_limit box pos inj (g ∘ φ) (fun n => nz _) a mem lim
  have inside : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have near := Filter.mem_of_superset (isOpen_ball.mem_nhds inside) pde
  have zT : T 0=b := z
  have mt : T 0∈basedData d := zT.symm ▸ mem
  obtain ⟨S,an,ag⟩ := ext T mt near
  have atT : AnalyticOnNhd ℝ T box.domain := by
    have ana := analytic_radial_of_germ box mt near an ag
    rw [zT] at ana; exact ana
  refine ⟨⟨φ,mono,b,mem,u,v,nu,nv,lim,lu,lv,a,jets,unif,z,pde,atT,alljets,tr,?_⟩⟩
  intro x hx L c eq
  have aff : AnalyticOnNhd ℝ (fun z => L z+c) box.domain := fun z _ => (L.analyticAt z).add analyticAt_const
  have ca : AnalyticOnNhd ℝ (inverseProjection ∘ T) box.domain := fun w hw => (inverseProjection.analyticAt _).comp (atT w hw)
  have all := ca.eqOn_of_preconnected_of_eventuallyEq
    aff (convex_ball _ _).isPreconnected hx eq
  apply non.self_of_nhds L c
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds inside) all
end
end Ericksen.Frame
