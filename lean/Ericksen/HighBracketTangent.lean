import Ericksen.NonaffineTangent

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local

/-- Subsequence extraction at a high-bracket sequence. Fixed scalar bounds for the
physical generator values supply both *nonzero* limiting translations. A common
analytic realization is an explicit remaining input after the radial construction. -/
theorem high_bracket_translation_tangent (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i, 0<d i)
    (inj : Function.Injective d) :
    Nonempty (RulerBox d) ∧ ∀ (box : RulerBox d) (g : ℕ → BasedFrame d), (∀ n, brackets (g n).state≠0) →
    Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ), 0<ε →
    (∀ n, ‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧
      ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)=
      t.field (Ericksen.Phase.placed (g n).chart x)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b∈basedData d, ∃ u v : V, u≠0 ∧ v≠0 ∧
      Tendsto (fun n => (g (φ n)).initial) atTop (𝓝 b) ∧
      Tendsto (fun n => s.field (inverseCoord (g (φ n)).chart (g (φ n)).point)) atTop (𝓝 u) ∧
      Tendsto (fun n => t.field (g (φ n)).point) atTop (𝓝 v) ∧
      (∀ w, Tendsto (fun n => cartesianWord w (g (φ n)).readings 0) atTop (𝓝 (rulerWord d w b))) ∧
      TendstoUniformlyOn (fun n => rayEndpoint box.flow (g (φ n)).initial) (rayEndpoint box.flow b) atTop (closedBall 0 box.flow.time) ∧
      ∀ a : ∀ n, AnalyticRulerExtension box (g (φ n)),
        let T := rayEndpoint box.flow b
        T 0=b ∧ (∀ w, TendstoUniformlyOn (fun n => cartesianWord w (a n).map) (cartesianWord w T) atTop box.domain) ∧
        (∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ T) x v=u) ∧
        (∀ᶠ x in 𝓝 (0:V), ∀ L : V →L[ℝ] V, ∀ c : V, ¬ inverseProjection ∘ T =ᶠ[𝓝 x] fun z => L z+c) := by
  refine ⟨exists_rulerBox d iso, ?_⟩
  intro box g nz high s t ε B pe band matchG
  let K := {v : V | ‖v‖∈Icc ε B}
  have comp : IsCompact K := (isCompact_closedBall (0:V) B).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    (fun v hv => by simpa only [mem_closedBall,dist_zero_right] using hv.2)
  let p := fun n => ((g n).initial,s.field (inverseCoord (g n).chart (g n).point),t.field (g n).point)
  have mem (n) := (g n).initial_mem pos inj (nz n)
  obtain ⟨⟨b,u,v⟩,⟨hb,hu,hv⟩,φ,mono,lim⟩ := ((compact_basedData d iso).prod (comp.prod comp)).tendsto_subseq
    (x := p) (fun n => ⟨mem n,(band n).1,(band n).2⟩)
  have uu : u≠0 := norm_pos_iff.mp (pe.trans_le hu.1)
  have vv : v≠0 := norm_pos_iff.mp (pe.trans_le hv.1)
  let f := fun n => g (φ n)
  have lim' : Tendsto (fun n => (f n).initial) atTop (𝓝 b) := continuous_fst.continuousAt.tendsto.comp lim
  have lu : Tendsto (fun n => s.field (inverseCoord (f n).chart (f n).point)) atTop (𝓝 u) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp lim
  have lv : Tendsto (fun n => t.field (f n).point) atTop (𝓝 v) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp lim
  refine ⟨φ,mono,b,hb,u,v,uu,vv,lim',lu,lv,based_jets_limit pos inj f (fun n => nz (φ n)) lim',
    rayEndpoint_uniform_limit _ box.large (fun n => box.contains _ (mem (φ n))) (box.contains _ hb) lim',?_⟩
  intro a
  obtain ⟨zero,_,jets⟩ := realized_ruler_limit box pos inj f (fun n => nz (φ n)) a hb lim'
  exact ⟨zero,jets,translation_blowup box pos inj f (fun n => nz (φ n)) (high.comp mono.tendsto_atTop)
    a hb lim' s t lu lv (fun n => matchG (φ n)),
    nonaffine_ruler_limit box pos inj f (fun n => nz (φ n)) a hb lim'⟩

end
end Ericksen.Frame
