import Ericksen.ContinuationPrefix

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology
open scoped unitInterval

/-- The continuation time is the supremum of all closed initial segments
which admit a lift from the prescribed point. -/
def continuationTime {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) : I := sSup {t | ∃ e,liftPrefix p a γ t e}

/-- Every time strictly before the supremum is attained by a physical
or abstract lift, irrespective of whether the supremum itself is attained. -/
theorem before_continuation_time {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) {t : I} (lt : t<continuationTime p a γ) :
    ∃ e,liftPrefix p a γ t e := by
  by_contra! absent
  have bound : continuationTime p a γ≤t:=by
    apply sSup_le
    rintro b ⟨e,h⟩
    exact le_of_not_gt fun tb=>(lift_prefix_restrict h tb.le).elim (fun w reached=>absent w reached)
  exact (not_le_of_gt lt) bound

/-- Any lifted prefix ends no later than the continuation time. -/
theorem prefix_le_continuation_time {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} {a e : E} {γ : C(I,X)} {t : I} (h : liftPrefix p a γ t e) : t≤continuationTime p a γ :=
  le_sSup (show t∈{b | ∃ w,liftPrefix p a γ b w} from ⟨e,h⟩)

/-- A section on one positive-radius ball continues any prefix ending at
its center for a strictly positive amount of parameter time unless already
at the final time. -/
theorem section_extends_prefix_time {X E : Type*} [PseudoMetricSpace X] [TopologicalSpace E]
    {p : E → X} {a e : E} {γ : C(I,X)} {t : I} (prefixLift : liftPrefix p a γ t e) (lt : t<1)
    {r : ℝ} (pr : 0<r) (s : X → E) (cs : ContinuousOn s (ball (p e) r))
    (atE : s (p e)=e) (right : ∀ x∈ball (p e) r,p (s x)=x) :
    ∃ b : I,t<b ∧ ∃ w,liftPrefix p a γ b w := by
  obtain ⟨δ,pδ,short⟩:=path_short_interval γ pr
  obtain ⟨b,tb,len⟩:=path_later_time lt pδ
  have ep:=lift_prefix_endpoint prefixLift
  rw [ep] at cs atE right
  exact ⟨b,tb,_,lift_prefix_append prefixLift tb.le s cs atE right (short t b tb.le len)⟩

/-- For a path which fails to reach its end through a projection with
positive-radius sections at every point, its first missing time is positive.
The set of attained times is exactly the half-open initial interval. -/
theorem first_missing_time {X E : Type*} [PseudoMetricSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) (start : p a=γ 0)
    (localSection : ∀ e,∃ r>0,∃ s : X → E,ContinuousOn s (ball (p e) r) ∧ s (p e)=e ∧
      ∀ x∈ball (p e) r,p (s x)=x) (fail : ¬∃ e,liftPrefix p a γ 1 e) :
    0<continuationTime p a γ ∧ ∀ t : I,(∃ e,liftPrefix p a γ t e) ↔ t<continuationTime p a γ := by
  let T:=continuationTime p a γ
  have advance {t : I} {e : E} (h : liftPrefix p a γ t e) (lt : t<1) : t<T:=by
    obtain ⟨r,pr,s,cs,base,tr⟩:=localSection e
    obtain ⟨b,gt,w,hw⟩:=section_extends_prefix_time h lt pr s cs base tr
    exact gt.trans_le (prefix_le_continuation_time hw)
  refine ⟨advance (lift_prefix_zero p a γ start) zero_lt_one,fun t=>⟨?_,before_continuation_time p a γ⟩⟩
  rintro ⟨e,h⟩
  apply advance h
  apply lt_of_le_of_ne le_top
  intro eq
  have ht : t=1:=eq
  exact fail ⟨e,ht ▸ h⟩

/-- Near a missing time T every realizing local section has radius below
any prescribed positive scale, in the sense that a radius-r section there
would continue the prefix all the way to T. -/
theorem missing_time_excludes_sections {X E : Type*} [PseudoMetricSpace X] [TopologicalSpace E]
    (p : E → X) (a : E) (γ : C(I,X)) {T : I} (miss : ¬∃ e,liftPrefix p a γ T e) (r : ℝ) (pr : 0<r) :
    ∃ δ>0,∀ (t : I) (e : E),t≤T → (T:ℝ)-t<δ → liftPrefix p a γ t e →
      ¬∃ s : X → E,ContinuousOn s (ball (p e) r) ∧ s (p e)=e ∧ ∀ x∈ball (p e) r,p (s x)=x := by
  obtain ⟨δ,pδ,short⟩:=path_short_interval γ pr
  refine ⟨δ,pδ,fun t e le len h=>?_⟩
  rintro ⟨s,cs,base,tr⟩
  rw [lift_prefix_endpoint h] at cs base tr
  exact miss ⟨_,lift_prefix_append h le s cs base tr (short t T le len)⟩
end
end Ericksen.Plane.Dilation
