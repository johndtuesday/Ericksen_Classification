import Ericksen.ReciprocalSphereSections

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- A scale-dependent local section at one lifted prefix endpoint forces
a quantitative lower bound on its budget if the path fails at T. This
argument also covers zero speed and zero budget. -/
theorem scaled_section_tail_lower {E X : Type*} [TopologicalSpace E] [PseudoMetricSpace X]
    (p : E → X) (a e : E) (γ : C(I,X)) (K : ℝ≥0) (lip : LipschitzWith K γ)
    {t T : I} (le : t≤T) (reached : liftPrefix p a γ t e) (miss : ¬∃ b,liftPrefix p a γ T b)
    {w B : ℝ} (pw : 0<w) (nn : 0≤B)
    (caps : ∀ s : ℝ,0<s → s*B≤1 → ∃ S : X → E,ContinuousOn S (ball (p e) (s*w)) ∧
      S (p e)=e ∧ ∀ x∈ball (p e) (s*w),p (S x)=x) : w≤B*((K:ℝ)*((T:ℝ)-t)) := by
  let R:=(K:ℝ)*((T:ℝ)-t)
  have nr : 0≤R:=mul_nonneg K.coe_nonneg (sub_nonneg.mpr le)
  apply le_of_not_gt
  intro bad
  change B*R<w at bad
  have scale : ∃ s : ℝ,0<s ∧ s*B≤1 ∧ R<s*w:=by
    rcases eq_or_lt_of_le nn with zero|pos
    · refine ⟨R/w+1,by positivity,by rw [←zero];simp,?_⟩
      rw [add_mul,div_mul_cancel₀ R pw.ne',one_mul];linarith
    · exact ⟨B⁻¹,inv_pos.mpr pos,(inv_mul_cancel₀ pos.ne').le,by rw [←div_eq_inv_mul,lt_div_iff₀ pos,mul_comm];exact bad⟩
  obtain ⟨s,ps,small,wide⟩:=scale
  obtain ⟨S,ct,base,right⟩:=caps s ps small
  rw [lift_prefix_endpoint reached] at ct base right
  refine miss ⟨_,lift_prefix_append reached le S ct base right ?_⟩
  intro u hu
  have h:=lip.dist_le_mul u t
  rw [show dist u t=(u:ℝ)-t from abs_of_nonneg (sub_nonneg.mpr hu.1)] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (show (u:ℝ)≤T from hu.2) _) K.coe_nonneg)).trans_lt wide

/-- One spectrum-only escape constant works for the brackets of the
original frame and of every reciprocal principal frame on its reversed
chart, along the very same failed spatial path and time parameter. -/
theorem two_ruler_terminal_escape {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1) (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (K : ℝ≥0),LipschitzWith K γ →
      ∀ (T : I),(¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e) →
      ∀ (t : I) (e : realizedSphereInverses d D Y),t≤T → liftPrefix (inverseSphereProjection d D Y) a γ t e →
      ∀ f : BasedFrame d,realizesSphereInverse D Y e.val f →
        w≤‖brackets f.state‖*((K:ℝ)*((T:ℝ)-t)) ∧
        ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart →
          w≤‖brackets g.state‖*((K:ℝ)*((T:ℝ)-t)) := by
  obtain ⟨v,pv,forward⟩:=missing_time_lipschitz_brackets pos inj
  obtain ⟨w,pw,rev⟩:=reciprocal_sphere_cap pos inj
  refine ⟨min v w,lt_min pv pw,fun D Y a γ K lip T miss t e le pre f rep=>⟨
    (min_le_left ..).trans (forward D Y a γ K lip T miss t e le pre f rep),fun g ch=>?_⟩⟩
  exact (min_le_right ..).trans (scaled_section_tail_lower _ a e γ K lip le pre miss pw (norm_nonneg _)
    (rev D Y e f rep g ch))
end
end Ericksen.Plane.Dilation
