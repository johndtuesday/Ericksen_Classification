import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval

/-- A continuous lift of the initial closed segment of a parameterized
path. Its starting point and its endpoint in the total space are specified. -/
def liftPrefix {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) (t : I) (e : E) : Prop :=
  ∃ L : I → E,ContinuousOn L (Icc 0 t) ∧ L 0=a ∧ L t=e ∧ ∀ u≤t,p (L u)=γ u

/-- The zero-time prefix is available at the prescribed mark. -/
theorem lift_prefix_zero {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) (start : p a=γ 0) : liftPrefix p a γ 0 a := by
  exact ⟨fun _=>a,continuousOn_const,rfl,rfl,fun u hu=>(show u=0 from le_antisymm hu bot_le) ▸ start⟩

/-- Restricting a lifted prefix realizes every earlier time. -/
theorem lift_prefix_restrict {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} {a e : E} {γ : C(I,X)} {t u : I} (h : liftPrefix p a γ t e) (hu : u≤t) :
    ∃ b,liftPrefix p a γ u b := by
  obtain ⟨L,ct,st,_,tracks⟩:=h
  exact ⟨L u,L,ct.mono (Icc_subset_Icc_right hu),st,rfl,fun v hv=>tracks v (hv.trans hu)⟩

/-- Projection at the endpoint of a lifted initial segment. -/
theorem lift_prefix_endpoint {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} {a e : E} {γ : C(I,X)} {t : I} (h : liftPrefix p a γ t e) : p e=γ t := by
  obtain ⟨L,_,_,endL,track⟩:=h
  rw [←endL];exact track _ le_rfl

/-- A full lift is equivalent to reaching time one. -/
theorem lift_prefix_one {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) :
    (∃ e,liftPrefix p a γ 1 e) ↔ ∃ L : C(I,E),L 0=a ∧ p ∘ L=γ := by
  constructor
  · rintro ⟨_,L,ct,st,_,track⟩
    rw [show Icc (0:I) 1=univ from Icc_bot_top] at ct
    exact ⟨⟨L,continuous_iff_continuousOn_univ.mpr ct⟩,st,funext fun u=>track u le_top⟩
  · rintro ⟨L,st,tr⟩
    exact ⟨L 1,L,L.continuous.continuousOn,st,rfl,fun u _=>congrFun tr u⟩

/-- Append one local section to an already lifted initial segment.
Both lifts agree at the joining time, including a degenerate final piece. -/
theorem lift_prefix_append {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} {a e : E} {γ : C(I,X)} {t b : I} (h : liftPrefix p a γ t e) (tb : t≤b)
    {U : Set X} (s : X → E) (cs : ContinuousOn s U) (base : s (γ t)=e)
    (right : ∀ x∈U,p (s x)=x) (land : MapsTo γ (Icc t b) U) : liftPrefix p a γ b (s (γ b)) := by
  classical
  obtain ⟨L,ct,st,finish,tr⟩:=h
  let K (v : I):=if v≤t then L v else s (γ v)
  have left (v) (hv : v∈Icc 0 t) : K v=L v:=if_pos hv.2
  have rightK (v) (hv : v∈Icc t b) : K v=s (γ v):=by
    rcases eq_or_lt_of_le hv.1 with g|g
    · subst v;exact (if_pos le_rfl).trans (finish.trans base.symm)
    · exact if_neg (not_le.mpr g)
  have unionS : Icc (0:I) b ⊆ Icc 0 t ∪ Icc t b:=by
    intro v hv;rcases le_total v t with le|le
    · exact Or.inl ⟨hv.1,le⟩
    · exact Or.inr ⟨le,hv.2⟩
  have ck:=cs.comp γ.continuous.continuousOn land
  refine ⟨K,(ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc (ct.congr left) (ck.congr rightK)).mono unionS,
    (left 0 ⟨le_rfl,bot_le⟩).trans st,rightK b ⟨tb,le_rfl⟩,?_⟩
  intro v hv
  rcases unionS ⟨bot_le,hv⟩ with u|u
  · rw [left v u];exact tr v u.2
  · rw [rightK v u];exact right _ (land u)

/-- For a continuous path, time intervals of a sufficiently small size
fit inside the radius-r ball about their own initial value. -/
theorem path_short_interval {X : Type*} [PseudoMetricSpace X] (γ : C(I,X)) {r : ℝ} (hr : 0<r) :
    ∃ δ>0,∀ t b : I,t≤b → (b:ℝ)-t<δ → MapsTo γ (Icc t b) (ball (γ t) r) := by
  obtain ⟨δ,pos,small⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous γ.continuous) r hr
  refine ⟨δ,pos,fun t b _ len u hu=>small ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤u from hu.1))]
  exact lt_of_le_of_lt (sub_le_sub_right (show (u:ℝ)≤b from hu.2) _) len

/-- Before the end of the parameter interval one can choose a strictly
later time at arbitrarily small positive distance. -/
theorem path_later_time {t : I} (lt : t<1) {δ : ℝ} (pos : 0<δ) :
    ∃ b : I,t<b ∧ (b:ℝ)-t<δ := by
  have ht : (t:ℝ)<1:=lt
  let b : I:=⟨min 1 ((t:ℝ)+δ/2),le_min zero_le_one (by linarith [t.2.1]),min_le_left ..⟩
  exact ⟨b,lt_min ht (by linarith),by change min 1 _ - _ < _;linarith [min_le_right 1 ((t:ℝ)+δ/2)]⟩
end
end Ericksen.Plane.Dilation
