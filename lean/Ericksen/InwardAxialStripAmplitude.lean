import Ericksen.ConvergentPhysicalStrip

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric
variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict a joint germ to a common square using the product maximum norm. -/
theorem inward_square_of_germ {p : ℝ×ℝ → Prop} (h : ∀ᶠ u in 𝓝 (0:ℝ×ℝ),p u) :
    ∃ b : ℝ,0<b ∧ ∀ r w : ℝ,|r|<b → |w|<b → p (r,w) := by
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨b,bp,fun r w hr hw => sub ?_⟩
  change max (dist r 0) (dist w 0)<b
  simpa only [Real.dist_eq,sub_zero] using max_lt hr hw

/-- Read all axial amplitudes at a single positive radius. The resulting analytic
function represents every ray on one rectangle of physical labels and radii. -/
theorem inward_analytic_strip_amplitude [CompleteSpace E] [CompleteSpace S] {H : S → E} {q : E → S} {R : E → E}
    (tube : InwardCaptureTube H q R) (aq : AnalyticAt ℝ q 0) {P : ℝ×ℝ → E}
    (ap : AnalyticAt ℝ P 0) (edge : ∀ w,P (0,w)=0) {x : ℝ → ℝ → E} {δ : ℝ} (dp : 0<δ)
    (measured : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,x w r=P (r,w) ∧
      HasDerivAt (x w) (r⁻¹ • R (x w r)) r) :
    ∃ (a : ℝ → S) (η : ℝ),0<η ∧ AnalyticOnNhd ℝ a (Ioo (-η) η) ∧
      ∀ r∈Ioo 0 η,∀ w∈Ioo (-η) η,q (x w r)=r • a w ∧ x w r=H (r • a w) := by
  obtain ⟨W,nh,cap⟩ := tube
  have tp : Tendsto P (𝓝 0) (𝓝 0) := (edge 0) ▸ ap.continuousAt.tendsto
  obtain ⟨b,bp,box⟩ := inward_square_of_germ (ap.eventually_analyticAt.and
    (tp.eventually (inter_mem nh aq.eventually_analyticAt)))
  obtain ⟨c,cp,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp measured
  let η := min (min b c) δ
  have ep : 0<η := lt_min (lt_min bp cp) dp
  have eb : η≤b := (min_le_left _ _).trans (min_le_left _ _)
  have ec : η≤c := (min_le_left _ _).trans (min_le_right _ _)
  have ed : η≤δ := min_le_right _ _
  let t := η/2
  have ht : t∈Ioo 0 η := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have data r (hr : r∈Ioo 0 η) w (hw : w∈Ioo (-η) η) :=
    sub (show r∈Ioo 0 c from ⟨hr.1,hr.2.trans_le ec⟩) w (abs_lt.mp ((abs_lt.mpr hw).trans_le ed))
  let a := fun w => t⁻¹ • q (P (t,w))
  have localAt r (hr : |r|<η) w (hw : w∈Ioo (-η) η) := box r w (hr.trans_le eb) ((abs_lt.mpr hw).trans_le eb)
  refine ⟨a,η,ep,fun w hw => ?_,?_⟩
  · have h := localAt t ((abs_of_pos ht.1).symm ▸ ht.2) w hw
    exact analyticAt_const.smul (h.2.2.comp (f:=fun v : ℝ => P (t,v)) (h.1.comp (f:=fun v : ℝ => (t,v)) (analyticAt_const.prod analyticAt_id)))
  · intro r hr w hw
    have at0 := (localAt 0 (by simpa using ep) w hw).1.comp (f:=fun v : ℝ => (v,w)) (analyticAt_id.prod analyticAt_const)
    have base : Tendsto (fun v => P (v,w)) (𝓝[>] 0) (𝓝 0) :=
      (edge w) ▸ at0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have limit : Tendsto (x w) (𝓝[>] 0) (𝓝 0) := base.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ep] with v hv; exact (data v hv w hw).1.symm)
    obtain ⟨v,law⟩ := cap η ep (x w) limit (fun u hu => by rw [(data u hu w hw).1]; exact
      (localAt u ((abs_of_pos hu.1).symm ▸ hu.2) w hw).2.1) (fun u hu => (data u hu w hw).2)
    have eq : a w=v := by simp only [a,←(data t ht w hw).1,(law t ht).1,smul_smul,inv_mul_cancel₀ ht.1.ne',one_smul]
    exact eq.symm ▸ law r hr

end
end Ericksen.Plane.CylinderModes
