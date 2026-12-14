import Ericksen.CartesianRulers

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local Compatibility
open scoped ContDiff

/-- One chosen signed principal frame of an actual incompressible chart. -/
structure BasedFrame (d : Vec 3) where
  chart : Chart
  inc : incompressible chart
  axes : V → Mat
  frame : ∀ᶠ y in 𝓝 (chart.place chart.base).coords, (axes y).det=1 ∧ (axes y).transpose*axes y=1 ∧
    spatialB chart y=BlockStress.conjugate (axes y) (Matrix.diagonal d) ∧
    ∀ i j, ContDiffAt ℝ ∞ (fun z => axes z i j) y

theorem basedFrame_of_chart (c : Chart) (inc : incompressible c) (d : Vec 3) (distinct : Function.Injective d)
    (spec : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (Matrix.diagonal d)) :
    ∃ g : BasedFrame d, g.chart=c := by
  obtain ⟨U,hU⟩ := oriented_eigenframe c d distinct spec
  exact ⟨⟨c,inc,U,hU⟩,rfl⟩

def BasedFrame.point {d} (g : BasedFrame d) := (g.chart.place g.chart.base).coords
def BasedFrame.state {d} (g : BasedFrame d) :=
  let e := eigenFrame d g.axes
  state17 e (measured e d) g.point
def BasedFrame.scale {d} (g : BasedFrame d) := ‖brackets g.state‖⁻¹
def BasedFrame.readings {d} (g : BasedFrame d) := chartReading g.chart d g.axes g.scale g.point
def BasedFrame.initial {d} (g : BasedFrame d) := g.readings 0

def spatialLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Fin 3 → E → E) (S : V → E)
    (x : V) := DifferentiableAt ℝ S x ∧ ∀ i, fderiv ℝ S x (basisVector i)=G i (S x)

/-- Actual frame and smooth reconstruction equations on one target neighborhood of the mark. -/
theorem BasedFrame.system {d} (g : BasedFrame d) (pos : ∀ i, 0<d i) (inj : Function.Injective d) :
    ∃ P : Set V, g.point∈P ∧ P⊆g.chart.target ∧
      (∀ y∈P, (g.axes y).transpose*g.axes y=1 ∧ spatialB g.chart y=BlockStress.conjugate (g.axes y) (Matrix.diagonal d)) ∧
      SmoothSystem P (eigenFrame d g.axes) (measured (eigenFrame d g.axes) d) d := by
  obtain ⟨N,b,sub,h⟩ := chart_smooth_system g.chart g.inc d pos inj g.axes (g.frame.mono fun _ hy => hy.2)
  obtain ⟨O,op,bo,_,spec⟩ := BlockStress.near_of_eventually g.chart.openTarget
    (g.chart.mapsTo _ g.chart.hasBase) g.frame
  refine ⟨N∩O,⟨b,bo⟩,fun y hy => sub hy.1,fun y hy => ⟨(spec y hy.2).2.1,(spec y hy.2).2.2.1⟩,
    h.op.inter op,h.spec,fun y hy => h.hx y hy.1,fun y hy => h.he y hy.1,
    fun y hy => h.hb y hy.1,fun y hy => h.raw y hy.1⟩

theorem BasedFrame.scaled_cartesian_germ {d} (g : BasedFrame d) (pos : ∀ i, 0<d i)
    (inj : Function.Injective d) (nz : brackets g.state≠0) :
    ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) g.readings x := by
  obtain ⟨P,b,sub,sp,h⟩ := g.system pos inj
  have ct : Continuous (fun x : V => g.point+g.scale • x) := continuous_const.add (continuous_const.smul continuous_id)
  have near := ct.continuousAt (x := 0).tendsto.eventually (by simpa using h.op.mem_nhds b)
  filter_upwards [near] with z hz
  exact chartReading_equation g.chart d pos g.axes sub h sp g.point (inv_ne_zero (norm_ne_zero_iff.mpr nz)) hz

/-- The finite based data of two actual rulers after normalization. Both frame Gram
conditions and the vanishing of the recentered placement are retained at a limit. -/
def basedData (d : Vec 3) : Set RulerData := {X | X.1∈scaledStates d ∧ ‖brackets X.1‖=1 ∧
    gram X.2.1 d ∧ gram X.2.2.1 (fun _ => 1) ∧ X.2.2.2=0}

theorem BasedFrame.initial_mem {d} (g : BasedFrame d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (nz : brackets g.state≠0) : g.initial∈basedData d := by
  obtain ⟨P,b,sub,sp,h⟩ := g.system pos inj
  have positive : 0<g.scale := inv_pos.mpr (norm_pos_iff.mpr nz)
  have state : g.initial.1=dilation g.scale g.state := by simp [BasedFrame.initial,BasedFrame.readings,chartReading,BasedFrame.state]
  have u : ‖brackets (dilation g.scale g.state)‖=1 := by
    rw [(block_dilation ..).1,norm_smul,Real.norm_of_nonneg positive.le, BasedFrame.scale,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  obtain ⟨a,c⟩ := chart_grams g.chart d pos g.axes (sub b) (sp _ b).1 (sp _ b).2
  refine ⟨state ▸ scaledStates_dilate (h.state_mem_scaled b) positive,state ▸ u,?_,?_,?_⟩
  · simpa [BasedFrame.initial,BasedFrame.readings,chartReading] using a
  · simpa [BasedFrame.initial,BasedFrame.readings,chartReading] using c
  · simp [BasedFrame.initial,BasedFrame.readings,chartReading]

private lemma gram_closed (d : Vec 3) : IsClosed {A : RulerColumns | gram A d} := by
  simp only [gram,setOf_forall]; apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
  exact isClosed_eq (continuous_finset_sum _ fun a _ => ((continuous_apply a).comp (continuous_apply i)).mul
    ((continuous_apply a).comp (continuous_apply j))) continuous_const

private lemma gram_bound {d : Vec 3} {A : RulerColumns} (h : gram A d) : ‖A‖≤1+‖d‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2; intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2; intro j
  have sq := Finset.single_le_sum (f := fun j => A i j * A i j) (fun a _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h i i,if_pos rfl] at sq
  change A i j*A i j≤d i at sq
  have b := (le_abs_self (d i)).trans (norm_le_pi_norm d i)
  rw [Real.norm_eq_abs]; apply abs_le.mpr; constructor <;> nlinarith only [sq,b,norm_nonneg d,sq_nonneg (A i j-1),sq_nonneg (A i j+1)]

/-- The closed Gram constraints at fixed lengths bound both Cartesian rulers. -/
theorem compact_gram_columns (d : Vec 3) : IsCompact {A : RulerColumns | gram A d} := by
  apply (isCompact_closedBall (0:RulerColumns) (1+‖d‖)).of_isClosed_subset (gram_closed d)
  intro A h
  simpa only [mem_closedBall,dist_zero_right] using gram_bound h

theorem compact_basedData (d : Vec 3) (iso : IsolatedBrackets d) : IsCompact (basedData d) := by
  have br : Continuous (fun X : RulerData => brackets X.1) := continuous_pi (fun i =>
    (continuous_apply (into17 (into15 i))).comp continuous_fst)
  have cl : IsClosed (basedData d) := ((scaledStates_closed d).preimage continuous_fst).inter
    ((isClosed_eq br.norm continuous_const).inter (((gram_closed d).preimage (continuous_fst.comp continuous_snd)).inter
    (((gram_closed _).preimage ((continuous_fst.comp continuous_snd).comp continuous_snd)).inter
    (isClosed_eq ((continuous_snd.comp continuous_snd).comp continuous_snd) continuous_const))))
  apply ((compact_bracket_band d iso 1 zero_le_one).prod ((isCompact_closedBall (0:RulerColumns) (1+‖d‖)).prod
    ((isCompact_closedBall (0:RulerColumns) (1+‖(fun _ : Fin 3 => (1:ℝ))‖)).prod (isCompact_singleton (x := (0:V)))))).of_isClosed_subset cl
  rintro X ⟨s,b,h,k,z⟩
  exact ⟨⟨s,b.le⟩,by simpa only [mem_closedBall,dist_zero_right] using gram_bound h,
    by simpa only [mem_closedBall,dist_zero_right] using gram_bound k,z⟩

private theorem rate_reg (d : Vec 3) (i : Fin 3) : ContDiff ℝ 1 (cartesianRate d i) :=
  contDiff_iff_contDiffAt.mpr (fun x => (cartesianRate_analytic d i x trivial).contDiffAt)

structure RulerBox (d : Vec 3) where
  bound : ℝ
  large : 1≤bound
  contains : ∀ X∈basedData d, ‖X‖≤bound
  flow : BoundedFlow (rayField (cartesianRate d)) bound

theorem exists_rulerBox (d : Vec 3) (iso : IsolatedBrackets d) : Nonempty (RulerBox d) := by
  obtain ⟨R,br⟩ := (compact_basedData d iso).exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := max 1 R
  exact ⟨⟨B,le_max_left _ _,fun x hx => (br x hx).trans (le_max_right _ _),
    (exists_bounded_flow _ (rayField_smooth _ (rate_reg d)) B).some⟩⟩

theorem RulerBox.agrees {d} (box : RulerBox d) (g : BasedFrame d) (pos : ∀ i, 0<d i)
    (inj : Function.Injective d) (nz : brackets g.state≠0) :
    rayEndpoint box.flow g.initial =ᶠ[𝓝 0] g.readings := by
  have near := g.scaled_cartesian_germ pos inj nz
  have h := rayEndpoint_germ _ (rate_reg d) box.flow box.large (S := g.readings) (y := 0) near
    (box.contains _ (g.initial_mem pos inj nz)) (fun _ h => h.1) (fun _ h => h.2)
  simpa only [zero_add] using h

/-- A single closed Cartesian ball and one subsequence for states, both frames and the
inverse placement. Each radial representative agrees with the physical germ at zero. -/
theorem actual_common_ball (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i, 0<d i)
    (inj : Function.Injective d) :
    ∃ box : RulerBox d, ∀ g : ℕ → BasedFrame d, (∀ n, brackets (g n).state≠0) →
      ∃ b∈basedData d, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (g (φ n)).initial) atTop (𝓝 b) ∧
      (∀ n, rayEndpoint box.flow (g n).initial =ᶠ[𝓝 0] (g n).readings) ∧
      TendstoUniformlyOn (fun n => rayEndpoint box.flow (g (φ n)).initial) (rayEndpoint box.flow b)
        atTop (closedBall 0 box.flow.time) := by
  obtain ⟨box⟩ := exists_rulerBox d iso
  refine ⟨box,?_⟩; intro g nz
  have mem (n) := (g n).initial_mem pos inj (nz n)
  obtain ⟨b,hb,φ,mono,lim⟩ := (compact_basedData d iso).tendsto_subseq mem
  exact ⟨b,hb,φ,mono,lim,fun n => box.agrees _ pos inj (nz n),
    rayEndpoint_uniform_limit _ box.large (fun n => box.contains _ (mem (φ n))) (box.contains _ hb) lim⟩

end
end Ericksen.Frame
