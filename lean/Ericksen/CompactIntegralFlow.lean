import Ericksen.GlobalCutoffFlow
import Ericksen.PrincipalWorkCharges
namespace Ericksen.OneTwist
open Set Filter Topology Metric Ericksen.Plane
open scoped ContDiff NNReal
noncomputable section

/-- A smooth autonomous field with a differentiable first integral has an
all-time solution through x if the corresponding level lies in a compact
set. No global bound on the field or on its derivative is assumed. -/
theorem complete_of_compact_integral_level {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : E → E} {Q : E → H} (smooth : ContDiff ℝ ∞ F) (reg : Differentiable ℝ Q)
    (invariant : ∀ x,fderiv ℝ Q x (F x)=0) (x : E) (K : Set E) (compact : IsCompact K)
    (inside : ∀ z,Q z=Q x → z∈K) :
    ∃ g : ℝ → E,g 0=x ∧ ∀ t,HasDerivAt g (F (g t)) t ∧ Q (g t)=Q x := by
  obtain ⟨cut⟩:=exists_compact_field_cutoff K F compact smooth
  obtain ⟨g,base,de⟩:=cutoff_complete_solution cut x
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun t=>(de t).continuousAt
  let S := {t : ℝ | Q (g t)=Q x}
  have closed : IsClosed S := isClosed_eq (reg.continuous.comp cont) continuous_const
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro t ht
    have near:=(cont.tendsto t).eventually (cut.agrees _ (inside _ ht))
    obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp near
    apply mem_of_superset (Metric.ball_mem_nhds t hr)
    intro s hs
    have dq (v : ℝ) (hv : v∈ball t r) : HasDerivAt (fun a=>Q (g a)) 0 v := by
      have h := (reg (g v)).hasFDerivAt.comp_hasDerivAt v (de v)
      have eq : cut.field (g v)=F (g v):=sub hv
      rw [eq,invariant] at h;exact h
    have eq:=Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
      (fun v hv=>(dq v hv).differentiableAt.differentiableWithinAt) (fun v hv=>(dq v hv).deriv)
      hs (Metric.mem_ball_self hr)
    exact eq.trans ht)
  have allS : S=univ := (IsClopen.eq_univ ⟨closed,op⟩ ⟨0,by change Q (g 0)=_;rw [base]⟩)
  refine ⟨g,base,fun t=>?_⟩
  have ht : t∈S := allS.symm ▸ mem_univ t
  exact ⟨(cut.agrees _ (inside _ ht)).self_of_nhds ▸ de t,ht⟩
end
end Ericksen.OneTwist
