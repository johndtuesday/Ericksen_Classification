import Ericksen.ScrewTranslationCylinder
import Ericksen.ExteriorPhysicalSection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Phase Cartesian ScrewExterior AmbientGerm

/-- A constant directional derivative of the full ambient inverse germ.
The two vectors use the actual target and source coordinates respectively. -/
def inverseTranslationGerm {X : Type*} {mark : X → V} (g : AmbientGerm mark) (b a : V) : Prop :=
  ∃ F : V → V,g.value=↑F ∧ ∀ᶠ z in 𝓝 (mark g.base),fderiv ℝ F z b=a

/-- Any representative of the same germ gives the identical derivative test. -/
theorem inverse_translation_rep {X : Type*} {mark : X → V} (g : AmbientGerm mark) (b a : V)
    (F : V → V) (rep : g.value=↑F) : inverseTranslationGerm g b a ↔
    ∀ᶠ z in 𝓝 (mark g.base),fderiv ℝ F z b=a := by
  refine ⟨fun ⟨G,h,p⟩ => ?_,fun p => ⟨F,rep,p⟩⟩
  have e : G=ᶠ[𝓝 (mark g.base)] F := Germ.coe_eq.mp (h.symm.trans rep)
  filter_upwards [eventually_eventually_nhds.mpr e,p] with z hz hp
  change G =ᶠ[𝓝 z] F at hz
  rwa [←hz.fderiv_eq]

/-- A full-neighborhood inverse translation law is both open and closed in
the analytic germ space, including over lower-dimensional label maps. -/
theorem inverse_translation_isClopen {X : Type*} [TopologicalSpace X] {mark : X → V}
    (cm : Continuous mark) (b a : V) :
    IsClopen {g : AmbientGerm mark | inverseTranslationGerm g b a} := by
  have near (g : AmbientGerm mark) : ∀ᶠ h in 𝓝 g,inverseTranslationGerm h b a ↔ inverseTranslationGerm g b a := by
    obtain ⟨F,an,rep⟩ := g.analytic
    obtain ⟨r,pr,hB⟩ := Metric.mem_nhds_iff.mp an.eventually_analyticAt
    let B := ball (mark g.base) r
    have go : mark g.base∈B := mem_ball_self pr
    have reg : AnalyticOnNhd ℝ (fun z => fderiv ℝ F z b) B := fun z hz =>
      ((ContinuousLinearMap.apply ℝ V b).analyticAt _).comp (hB hz).fderiv
    have move {x y : V} (hx : x∈B) (hy : y∈B)
        (v : ∀ᶠ z in 𝓝 x,fderiv ℝ F z b=a) : ∀ᶠ z in 𝓝 y,fderiv ℝ F z b=a :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun _ h =>
        reg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=a))
          (convex_ball _ _).isPreconnected hx v h
    have member : g∈graph F (mark ⁻¹' B) := ⟨go,rep⟩
    filter_upwards [(graph_open F (isOpen_ball.preimage cm)).mem_nhds member] with h eq
    rw [inverse_translation_rep h b a F eq.2,inverse_translation_rep g b a F rep]
    exact ⟨move eq.1 go,move go eq.1⟩
  constructor
  · apply isOpen_compl_iff.mp
    exact isOpen_iff_mem_nhds.mpr fun g hg => (near g).mono fun h eq yes => hg (eq.mp yes)
  · exact isOpen_iff_mem_nhds.mpr fun g hg => (near g).mono fun h eq => eq.mpr hg

/-- One exact ambient patch suffices everywhere on a connected family of
analytic inverse germs. The same two vectors are carried all the way. -/
theorem inverse_translation_on_connected_family {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PreconnectedSpace Y] {mark : X → V} (cm : Continuous mark)
    (S : C(Y,AmbientGerm mark)) (x y : Y) (b a : V) (h : inverseTranslationGerm (S x) b a) :
    inverseTranslationGerm (S y) b a := by
  have cl := (inverse_translation_isClopen cm b a).preimage S.continuous
  have all := cl.eq_univ ⟨x,h⟩
  exact (Set.eq_univ_iff_forall.mp all) y

/-- On the based physical exterior, an exact translation law on any ambient
representative returns to the original Cartesian inverse, with no radius loss
or normalization of the translation vectors. -/
theorem exterior_translation_returns {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {t : Generator 0} {q : V}
    (m : PhysicalMeridian t q f.point) {r : ℝ} (base : r<m.radius)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (first : S (meridianBase m base)=sheet (inverseCoord f.chart) (meridianBase m base))
    (x : Domain r) (b a : V) (patch : inverseTranslationGerm (S x) b a) :
    ∀ᶠ y in 𝓝 f.point,fderiv ℝ (inverseCoord f.chart) y b=a := by
  let o := meridianBase m base
  let path : C(unitInterval,Domain r) := ⟨fun v=>straight x v o,
    (straight_continuous x).comp (continuous_id.prodMk continuous_const)⟩
  have start : path 0=x := straight_start x o
  have finish : path 1=o := straight_finish x o
  have atBase := inverse_translation_on_connected_family (meridianMark_continuous m r) (S.comp path) 0 1 b a
    (by simpa only [ContinuousMap.comp_apply,start] using patch)
  change inverseTranslationGerm (S (path 1)) b a at atBase
  rw [finish,first] at atBase
  have an : AnalyticAt ℝ (inverseCoord f.chart) (meridianMark m o) := by
    rw [meridianMark_base]; exact inverse_analytic_at_mark (isolated_both_rulers pos inj).1 pos inj f
  have mem := (sheet_graph (inverseCoord f.chart) an (inverseCoord f.chart) univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  have law := (inverse_translation_rep _ b a _ mem.2).mp atBase
  simpa only [sheet_base,meridianMark_base,o] using law

/-- An exact axial translation on one ambient patch of the actual based
exterior forces cylinder agreement on the original chart. -/
theorem cylinder_of_exterior_spin_translation {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0)
    (ns : s.spin≠0) (push : forwardMatch f s t) {q : V} (m : PhysicalMeridian t q f.point)
    {r : ℝ} (base : r<m.radius) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (first : S (meridianBase m base)=sheet (inverseCoord f.chart) (meridianBase m base))
    (x : Domain r) (b : V) (patch : inverseTranslationGerm (S x) b s.spin) :
    Nonempty (MarkedCylinder f.chart) := by
  have back := exterior_translation_returns f pos inj m base S first x b s.spin patch
  have field (v z : V) : (KillingData.generator (0,v)).field z=v := by
    simp [KillingData.generator_field,KillingData.field]
  have fr := forward_push_of_inverse_germ f.chart (KillingData.generator (0,s.spin)) (KillingData.generator (0,b))
    (by simpa only [field] using back)
  exact cylinder_of_transverse_translation f pos inj s t s.spin b push
    (by simpa only [field] using fr) (fun e => ns (dotProduct_self_eq_zero.mp e))

end
end Ericksen.Plane.CylinderModes
