import Ericksen.MaximalSpherePathLift
import Ericksen.ScaledProperInverseRadius

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal
local notation "𝕊" => {x : V // dot x x=1}

/-- On every tail ending at a missing time, the marked bracket norm times
the largest Cartesian displacement from the initial point is bounded below
by a positive spectrum-only constant. The estimate holds for every physical
representative, including at the original mark. -/
theorem missing_time_bracket_displacement {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1) (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (T : I),
      (¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e) →
      ∀ (t : I) (e : realizedSphereInverses d D Y),t≤T → liftPrefix (inverseSphereProjection d D Y) a γ t e →
        ∀ f : BasedFrame d,realizesSphereInverse D Y e.val f →
          ∃ u∈Icc t T,w≤‖brackets f.state‖*dist (γ u) (γ t) := by
  obtain ⟨w,pw,caps⟩:=scaled_physical_cap_sections pos inj
  refine ⟨w,pw,fun D Y a γ T miss t e le h f rep=>?_⟩
  let B:=‖brackets f.state‖
  have compact : IsCompact (Icc t T):=isClosed_Icc.isCompact
  have ct : Continuous (fun u=>dist (γ u) (γ t)):=γ.continuous.dist continuous_const
  obtain ⟨u,hu,peak⟩:=compact.exists_isMaxOn (nonempty_Icc.mpr le) ct.continuousOn
  let R:=dist (γ u) (γ t)
  have nr : 0≤R:=dist_nonneg
  refine ⟨u,hu,le_of_not_gt fun bad=>?_⟩
  change B*R<w at bad
  have scale : ∃ k : ℝ,0<k ∧ k*B≤1 ∧ R<k*w:=by
    rcases eq_or_lt_of_le (norm_nonneg (brackets f.state)) with zero|pB
    · refine ⟨R/w+1,by positivity,by change (R/w+1)*‖brackets f.state‖≤1;rw [←zero];norm_num,?_⟩
      rw [add_mul,div_mul_cancel₀ R pw.ne',one_mul];linarith
    · refine ⟨B⁻¹,inv_pos.mpr pB,le_of_eq (inv_mul_cancel₀ pB.ne'),?_⟩
      rw [←div_eq_inv_mul,lt_div_iff₀ pB,mul_comm];exact bad
  obtain ⟨k,pk,small,wide⟩:=scale
  obtain ⟨s,cs,base,right⟩:=caps D Y e f rep k pk small
  have ep : e.val.base=γ t:=lift_prefix_endpoint (p:=inverseSphereProjection d D Y) h
  rw [ep] at cs base right
  exact miss ⟨_,lift_prefix_append h le s cs base right (fun v hv=>(peak hv).trans_lt wide)⟩

/-- On a K-Lipschitz sphere path the same obstruction gives the explicit
lower bound w ≤ B K (T-t), in the original path parameter. -/
theorem missing_time_lipschitz_brackets {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (D Y : Generator 1) (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (K : ℝ≥0),
      LipschitzWith K γ → ∀ T : I,(¬∃ e,liftPrefix (inverseSphereProjection d D Y) a γ T e) →
      ∀ (t : I) (e : realizedSphereInverses d D Y),t≤T → liftPrefix (inverseSphereProjection d D Y) a γ t e →
      ∀ f : BasedFrame d,realizesSphereInverse D Y e.val f → w≤‖brackets f.state‖*((K:ℝ)*((T:ℝ)-(t:ℝ))) := by
  obtain ⟨w,pw,bound⟩:=missing_time_bracket_displacement pos inj
  refine ⟨w,pw,fun D Y a γ K lip T miss t e le h f rep=>?_⟩
  obtain ⟨u,hu,large⟩:=bound D Y a γ T miss t e le h f rep
  have distBound:=lip.dist_le_mul u t
  have timeDist : dist u t=(u:ℝ)-(t:ℝ):=abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤u from hu.1))
  rw [timeDist] at distBound
  exact large.trans (mul_le_mul_of_nonneg_left (distBound.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (show (u:ℝ)≤T from hu.2) _) K.coe_nonneg)) (norm_nonneg _))

/-- A normalized fully twisting matched chart produces a specific sphere
path, a positive first missing time and a unique physical lift before that
time. Every chart representing its germ escapes every bounded bracket band. -/
theorem fully_twisting_first_missing_time {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (center : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1)
    (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (a : realizedSphereInverses d D Y) (γ : C(I,𝕊)) (T : I),realizesSphereInverse D Y a.val f ∧
      γ 0=a.val.base ∧ 0<T ∧ (∀ t,(∃ e,liftPrefix (inverseSphereProjection d D Y) a γ t e) ↔ t<T) ∧
      ∃ L : I → realizedSphereInverses d D Y,ContinuousOn L (Iio T) ∧ L 0=a ∧
        (∀ t<T,(L t).val.base=γ t ∧ ∀ e,liftPrefix (inverseSphereProjection d D Y) a γ t e ↔ e=L t) ∧
        ∀ M : ℝ,∃ δ>0,∀ t<T,(T:ℝ)-t<δ → ∀ g : BasedFrame d,realizesSphereInverse D Y (L t).val g →
          M<‖brackets g.state‖ := by
  obtain ⟨z,rep⟩:=physical_inverse_seed pos inj D Y f unit push
  let a : realizedSphereInverses d D Y:=⟨z,f,rep⟩
  obtain ⟨γ,start,fail⟩:=twisting_mark_has_unliftable_path pos inj D Y center a f rep twist
  obtain ⟨pt,reached,L,ct,st,all,esc⟩:=physical_path_first_obstruction pos inj D Y a γ start fail
  exact ⟨a,γ,_,rep,start,pt,reached,L,ct,st,fun t ht=>⟨(all t ht).1,
    fun e=>⟨(all t ht).2.2 e,fun eq=>eq ▸ (all t ht).2.1⟩⟩,esc⟩
end
end Ericksen.Plane.Dilation
