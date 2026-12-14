import Ericksen.MovingScrewDilation
import Ericksen.PhysicalPhase

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian

/-- A sequence of rigid motions with common angular part and converging
Cartesian translation. Its value may be evaluated at unbounded marks. -/
structure MovingMotion where
  nominal : Generator 0
  offset : ℕ → V
  vanishing : Tendsto offset atTop (𝓝 0)

def MovingMotion.motion (s : MovingMotion) (n : ℕ) : Generator 0 :=
  {s.nominal with translation:=s.nominal.translation+s.offset n}

theorem MovingMotion.field (s : MovingMotion) (n : ℕ) (x : V) :
    (s.motion n).field x=s.nominal.field x+s.offset n := by simp [MovingMotion.motion,Generator.field,add_assoc]

/-- The moving and nominal generator readings have the same limit along
any sequence of marks, even when those marks escape. -/
theorem MovingMotion.reading_limit (s : MovingMotion) (x : ℕ → V) {v : V} :
    Tendsto (fun n=>(s.motion n).field (x n)) atTop (𝓝 v) ↔
      Tendsto (fun n=>s.nominal.field (x n)) atTop (𝓝 v) := by
  constructor
  · intro h; simpa only [s.field,add_sub_cancel_right,sub_zero] using h.sub s.vanishing
  · intro h; simpa only [s.field,add_zero] using h.add s.vanishing

def MovingMotion.subsequence (s : MovingMotion) (φ : ℕ → ℕ) (mono : StrictMono φ) : MovingMotion :=
  ⟨s.nominal,s.offset ∘ φ,s.vanishing.comp mono.tendsto_atTop⟩

/-- The finite inverse equations use the actual moving screws at each index.
After the bracket zoom the common angular matrices are multiplied by a
vanishing scale. The limiting translations are matched on the whole ball. -/
theorem moving_translation_blowup {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) (s t : MovingMotion) {u v : V}
    (su : Tendsto (fun n => (s.motion n).field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u))
    (tv : Tendsto (fun n => (t.motion n).field (g n).point) atTop (𝓝 v))
    (matchG : ∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x ((s.motion n).field x)=
      (t.motion n).field (Ericksen.Phase.placed (g n).chart x)) :
    ∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ rayEndpoint box.flow b) x v=u := by
  let S := rayEndpoint box.flow b
  obtain ⟨_,laws,cvg⟩ := realized_ruler_limit box pos inj g nz a hb lim
  have small : Tendsto (fun n => (g n).scale) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp high
  intro x hx
  have lx : Tendsto (fun n => (a n).map x) atTop (𝓝 (S x)) := (cvg []).tendsto_at hx
  have vi : Tendsto (fun n => (t.motion n).field (g n).point+(g n).scale • t.nominal.rotation x) atTop (𝓝 v) := by
    simpa using tv.add (small.smul (tendsto_const_nhds (x := t.nominal.rotation x)))
  have sc := su.add (small.smul (((s.nominal.rotation.continuous.comp inverseProjection.continuous).continuousAt.tendsto).comp lx))
  have rhs : Tendsto (fun n => (s.motion n).field (inverseCoord (g n).chart (g n).point)+(g n).scale • s.nominal.rotation (inverseProjection ((a n).map x)))
      atTop (𝓝 u) := by simpa using sc
  have lc : Continuous (fun z : RulerData × V => inverseDifferential d z.1 z.2) := by
    have eq (z : RulerData × V) : inverseDifferential d z.1 z.2=
        ∑ i, z.2 i • inverseDifferential d z.1 (basisVector i) := by
      have h : z.2=∑ i, z.2 i • basisVector i := by ext j; simp [basisVector]
      conv_lhs => rw [h,map_sum]; simp only [map_smul]
    simp_rw [eq]; apply continuous_finset_sum; intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_iff_continuousAt.mpr
      (fun y => (inverseDifferential_analytic d (basisVector i) y trivial).continuousAt)).comp continuous_fst)
  have lhs := lc.continuousAt.tendsto.comp (lx.prodMk_nhds vi)
  have unique := tendsto_nhds_unique lhs (rhs.congr (fun n => ((a n).kill_on pos inj (nz n) (s.motion n) (t.motion n) (matchG n) x hx).symm))
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw (laws x hx))).fderiv]; exact unique

/-- A moving high-bracket family with nonzero finite velocity limits has
a nonaffine analytic translation tangent on a common ball. The nominal
motion records the limiting velocities only. The finite push hypothesis
uses the physical motion at each index. -/
theorem moving_analytic_tangent {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,
    ∀ (g : ℕ → BasedFrame d) (s t : MovingMotion) (u v : V),u≠0 → v≠0 →
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    Tendsto (fun n=>(s.motion n).field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u) →
    Tendsto (fun n=>(t.motion n).field (g n).point) atTop (𝓝 v) →
    (∀ n,forwardMatch (g n) (s.motion n) (t.motion n)) →
    ∃ q : AnalyticTranslationTangent box g s.nominal t.nominal,q.u=u ∧ q.v=v := by
  obtain ⟨box,ext⟩:=uniform_ruler_germs d iso
  refine ⟨box,?_⟩
  intro g s t u v nu nv nz high su tv physical
  obtain ⟨b,mem,φ,mono,lim⟩:=(compact_basedData d iso).tendsto_subseq (fun n=>(g n).initial_mem pos inj (nz n))
  let T:=rayEndpoint box.flow b
  have ex (n) : Nonempty (AnalyticRulerExtension box (g (φ n))) := by
    let f:=g (φ n)
    obtain ⟨S,an,ag⟩:=ext f.readings (f.initial_mem pos inj (nz _)) (f.scaled_cartesian_germ pos inj (nz _))
    exact ⟨⟨S,an,ag⟩⟩
  let a:=fun n=>(ex n).some
  obtain ⟨z,pde,alljets⟩:=realized_ruler_limit box pos inj (g ∘ φ) (fun n=>nz _) a mem lim
  have tr:=moving_translation_blowup box pos inj (g ∘ φ) (fun n=>nz _) (high.comp mono.tendsto_atTop)
    a mem lim (s.subsequence φ mono) (t.subsequence φ mono) (su.comp mono.tendsto_atTop)
    (tv.comp mono.tendsto_atTop) (fun n=>physical _)
  have non:=nonaffine_ruler_limit box pos inj (g ∘ φ) (fun n=>nz _) a mem lim
  have jets:=based_jets_limit pos inj (g ∘ φ) (fun n=>nz _) lim
  have unif:=rayEndpoint_uniform_limit box.flow box.large (fun n=>box.contains _ ((g (φ n)).initial_mem pos inj (nz _))) (box.contains _ mem) lim
  have inside : (0:V)∈box.domain := mem_ball_self box.flow.time_pos
  have near := Filter.mem_of_superset (isOpen_ball.mem_nhds inside) pde
  have zT : T 0=b := z
  have mt : T 0∈basedData d := zT.symm ▸ mem
  obtain ⟨S,an,ag⟩ := ext T mt near
  have atT : AnalyticOnNhd ℝ T box.domain := by
    have ana := analytic_radial_of_germ box mt near an ag
    rw [zT] at ana; exact ana
  refine ⟨⟨φ,mono,b,mem,u,v,nu,nv,lim,((s.reading_limit _).mp su).comp mono.tendsto_atTop,((t.reading_limit _).mp tv).comp mono.tendsto_atTop,a,jets,unif,z,pde,atT,alljets,tr,?_⟩,rfl,rfl⟩
  intro x hx L c eq
  have aff : AnalyticOnNhd ℝ (fun z => L z+c) box.domain := fun z _ => (L.analyticAt z).add analyticAt_const
  have ca : AnalyticOnNhd ℝ (inverseProjection ∘ T) box.domain := fun w hw => (inverseProjection.analyticAt _).comp (atT w hw)
  have all := ca.eqOn_of_preconnected_of_eventuallyEq
    aff (convex_ball _ _).isPreconnected hx eq
  apply non.self_of_nhds L c
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds inside) all

end
end Ericksen.Plane.ScrewExterior
