import Ericksen.CutoffFlowEstimates

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {V : E → E}

/-- Zero-time joint regularity at points of an invariant set propagates in
both time directions. The set need not have interior. -/
theorem cutoff_flow_smooth_of_zero (W : CompactFieldCutoff K V)
    (S₀ : Set E) (inside : ∀ t, MapsTo (fun x => cutoffFlow W (t,x)) S₀ S₀)
    (atZero : ∀ x ∈ S₀, ContDiffAt ℝ 2 (cutoffFlow W) (0,x)) (x : E) (hx : x ∈ S₀) :
    ∀ t, ContDiffAt ℝ 2 (cutoffFlow W) (t,x) := by
  let P := cutoffFlow W
  let S := {t : ℝ | ContDiffAt ℝ 2 P (t,x)}
  have shift (a t : ℝ) (ha : a ∈ S) (h : ContDiffAt ℝ 2 P (t-a,P (a,x))) : t ∈ S := by
    have slice : ContDiffAt ℝ 2 (fun p : ℝ × E => P (a,p.2)) (t,x) :=
      (show ContDiffAt ℝ 2 P (a,x) from ha).comp (t,x) (contDiffAt_const.prodMk contDiffAt_snd)
    have shiftTime : ContDiffAt ℝ 2 (fun p : ℝ × E => p.1-a) (t,x) := contDiffAt_fst.sub contDiffAt_const
    have eq : P = fun p : ℝ × E => P (p.1-a,P (a,p.2)) := by
      funext p
      simpa only [sub_add_cancel] using cutoff_flow_add W (p.1-a) a p.2
    change ContDiffAt ℝ 2 P (t,x)
    rw [eq]
    exact h.comp (t,x) (shiftTime.prodMk slice)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    exact (continuous_id.prodMk continuous_const).continuousAt
      ((show ContDiffAt ℝ 2 P (a,x) from ha).eventually (by norm_num))
  have cl : IsClosed S := by
    apply isClosed_of_closure_subset
    intro t ht
    have localReg := (atZero _ (inside t hx)).eventually (by norm_num)
    have cont : Continuous (fun a : ℝ => (t-a,P (a,x))) :=
      (continuous_const.sub continuous_id).prodMk ((cutoff_flow_continuous W).comp (continuous_id.prodMk continuous_const))
    have near : ∀ᶠ a in 𝓝 t, ContDiffAt ℝ 2 P (t-a,P (a,x)) :=
      (show Tendsto (fun a : ℝ => (t-a,P (a,x))) (𝓝 t) (𝓝 (0,P (t,x))) by simpa using cont.tendsto t) localReg
    obtain ⟨a,ha,h⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually near).exists
    exact shift a t ha h
  have all := (show IsClopen S from ⟨cl,op⟩).eq_univ ⟨0,atZero x hx⟩
  exact fun t => show t ∈ S from all ▸ mem_univ t

end
end Ericksen.Plane
