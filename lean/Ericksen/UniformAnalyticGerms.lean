import Ericksen.PhysicalPathEquation
import Ericksen.RulerPathFields
import Ericksen.RealizedLimits

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem analytic_endpoint_patch (G : Fin 3 → E → E) (A : ∀ i, AnalyticArcLift (G i)) (c : E) :
    ∃ H : V × E → E, ∃ r>0, ∀ᶠ a in 𝓝 c,
      (∀ x∈ball (0:V) r, AnalyticAt ℝ H (x,a)) ∧
      ∀ S : V → E, S 0=a → (∀ᶠ y in 𝓝 (0:V), spatialLaw G S y) →
        (fun x => H (x,a)) =ᶠ[𝓝 0] S := by
  let P (i : Fin 3) (p : Arc E) := volterra ((A i).act p)
  have reg (i p) : AnalyticAt ℝ (P i) p := ((volterra (E := E)).analyticAt _).comp ((A i).analytic p trivial)
  obtain ⟨h,ha,eq⟩ := analytic_integral_inverse P reg (constantArc c)
  let one : UnitTime := ⟨1,zero_le_one,le_rfl⟩
  let H (z : V × E) := h (z.1,constantArc z.2) one
  have input : AnalyticAt ℝ (fun z : V × E => (z.1,constantArc z.2)) (0,c) :=
    analyticAt_fst.prod (((constantArc (E := E)).analyticAt _).comp analyticAt_snd)
  have curve := ha.comp (f := fun z : V × E => (z.1,constantArc z.2)) input
  have Hc : AnalyticAt ℝ H (0,c) :=
    ((ContinuousMap.evalCLM ℝ one : Arc E →L[ℝ] E).analyticAt _).comp
      (f := fun z : V × E => h (z.1,constantArc z.2)) curve
  obtain ⟨r,pr,bd⟩ := Metric.mem_nhds_iff.mp Hc.eventually_analyticAt
  have source : ∀ᶠ a in 𝓝 c, ∀ᶠ z : V × Arc E in 𝓝 (0,constantArc a),
      h (z.1,z.2-∑ i,z.1 i • P i z.2)=z.2 := by
    have ct : Continuous (fun a : E => ((0:V),constantArc a)) := continuous_const.prodMk constantArc.continuous
    exact ct.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr eq)
  refine ⟨H,r,pr,?_⟩
  filter_upwards [ball_mem_nhds c pr,source] with a near src
  constructor
  · intro x hx; apply bd
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hx,near⟩
  · intro S z law
    have ct := physicalArc_tendsto law.self_of_nhds.1.continuousAt
    rw [z] at ct
    have both := tendsto_id.prodMk_nhds ct
    filter_upwards [both.eventually src,physicalArc_equation G A S law] with x hx he
    change h (x,physicalArc S x-∑ i,x i • P i (physicalArc S x))=physicalArc S x at hx
    change h (x,constantArc a) one=S x
    rw [show physicalArc S x-∑ i,x i • P i (physicalArc S x)=constantArc a from he.1.trans (congrArg _ z)] at hx
    rw [hx]; exact he.2

theorem compact_analytic_germ_radius (G : Fin 3 → E → E) (A : ∀ i, AnalyticArcLift (G i))
    {K : Set E} (compact : IsCompact K) :
    ∃ r>0, ∀ S : V → E, S 0∈K → (∀ᶠ y in 𝓝 (0:V), spatialLaw G S y) →
      ∃ f : V → E, AnalyticOnNhd ℝ f (ball 0 r) ∧ f =ᶠ[𝓝 0] S := by
  let M (D : Set E) (r : ℝ) := ∀ S : V → E, S 0∈D → (∀ᶠ y in 𝓝 (0:V), spatialLaw G S y) →
    ∃ f : V → E, AnalyticOnNhd ℝ f (ball 0 r) ∧ f =ᶠ[𝓝 0] S
  change ∃ r>0, M K r
  apply compact.induction_on (p := fun D => ∃ r>0, M D r)
  · exact ⟨1,zero_lt_one,fun _ h => h.elim⟩
  · intro s t sub h; obtain ⟨r,pr,hr⟩ := h
    exact ⟨r,pr,fun S mem => hr S (sub mem)⟩
  · rintro s t ⟨r,pr,hr⟩ ⟨u,pu,hu⟩
    refine ⟨min r u,lt_min pr pu,?_⟩; intro S mem law
    rcases mem with h|h
    · obtain ⟨f,an,ag⟩ := hr S h law; exact ⟨f,an.mono (ball_subset_ball (min_le_left _ _)),ag⟩
    · obtain ⟨f,an,ag⟩ := hu S h law; exact ⟨f,an.mono (ball_subset_ball (min_le_right _ _)),ag⟩
  · intro c _
    obtain ⟨H,r,pr,near⟩ := analytic_endpoint_patch G A c
    obtain ⟨U,hU,prop⟩ := near.exists_mem
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,r,pr,?_⟩; intro S mem law
    obtain ⟨an,ag⟩ := prop _ mem
    exact ⟨fun x => H (x,S 0),fun x hx => (an x hx).comp (f := fun z : V => (z,S 0)) (analyticAt_id.prod analyticAt_const),ag S rfl law⟩

def RulerBox.shorten {d} (b : RulerBox d) (r : ℝ) (pr : 0<r) : RulerBox d :=
  {b with flow := {b.flow with time := min b.flow.time r, time_pos := lt_min b.flow.time_pos pr
                               equation := fun a ha t h => b.flow.equation a ha t ⟨h.1,h.2.trans (min_le_left _ _)⟩
                               displacement := fun a ha t h => b.flow.displacement a ha t ⟨h.1,h.2.trans (min_le_left _ _)⟩
                               dependence := fun a ha c hc t h => b.flow.dependence a ha c hc t ⟨h.1,h.2.trans (min_le_left _ _)⟩}}

theorem uniform_ruler_germs (d : Vec 3) (iso : IsolatedBrackets d) :
    ∃ box : RulerBox d, ∀ S : V → RulerData, S 0∈basedData d →
      (∀ᶠ y in 𝓝 (0:V), spatialLaw (cartesianRate d) S y) →
        ∃ f, AnalyticOnNhd ℝ f box.domain ∧ f =ᶠ[𝓝 0] S := by
  obtain ⟨b⟩ := exists_rulerBox d iso
  obtain ⟨r,pr,h⟩ := compact_analytic_germ_radius (cartesianRate d) (cartesianArcLift d) (compact_basedData d iso)
  refine ⟨b.shorten r pr,?_⟩; intro S mem eq
  obtain ⟨f,an,ag⟩ := h S mem eq
  exact ⟨f,an.mono (ball_subset_ball (min_le_right _ _)),ag⟩

theorem common_analytic_ruler_extensions (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d, ∀ g : BasedFrame d, brackets g.state≠0 →
      Nonempty (AnalyticRulerExtension box g) := by
  obtain ⟨box,h⟩ := uniform_ruler_germs d iso
  refine ⟨box,?_⟩; intro g nz
  obtain ⟨f,an,ag⟩ := h g.readings (g.initial_mem pos inj nz) (g.scaled_cartesian_germ pos inj nz)
  exact ⟨⟨f,an,ag⟩⟩
end
end Ericksen.Frame
