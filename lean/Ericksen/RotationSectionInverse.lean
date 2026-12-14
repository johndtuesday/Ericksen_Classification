import Ericksen.GlobalRadiusHeightSection
namespace Ericksen.OneTwist
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- The inverse to the radius-height map is analytic near every
positive-radius point, with both inverse identities on their proper domains. -/
theorem radius_height_analytic_inverse (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) :
    ∃ Q : ℝ × ℝ → ℝ × ℝ,(∀ p,Q (P p)=p) ∧
      ∀ y : ℝ × ℝ,0<y.1 → P (Q y)=y ∧ AnalyticAt ℝ Q y := by
  obtain ⟨H,agree⟩:=radius_height_global_homeomorphism P an pos hc low
  have openHalf : IsOpen {y : ℝ × ℝ | 0<y.1}:=isOpen_lt continuous_const continuous_fst
  have emb : IsOpenEmbedding P:=by
    have eq : P=Subtype.val ∘ H:=funext fun p=>(agree p).symm
    rw [eq];exact openHalf.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  let E:=emb.toPartialHomeomorph P
  have src : ∀ y : ℝ × ℝ,0<y.1 → y∈E.target:=by
    intro y hy
    rw [show E.target=range P from emb.toPartialHomeomorph_target P]
    refine ⟨H.symm ⟨y,hy⟩,?_⟩
    rw [←agree,H.apply_symm_apply]
  refine ⟨E.symm,fun p=>E.left_inv (by simp [E]),fun y hy=>⟨E.right_inv (src y hy),?_⟩⟩
  let p:=E.symm y
  let e:=(LinearEquiv.ofBijective (fderiv ℝ P p).toLinearMap ((radius_height_local_inverse P an pos hc low).1 p)).toContinuousLinearEquiv
  apply ContDiffAt.analyticAt
  exact E.contDiffAt_symm (src y hy) (show HasFDerivAt P (e : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) p from (an p).differentiableAt.hasFDerivAt)
    (an p).contDiffAt

/-- A positive smooth extension of the identity radius above twice m. It
allows a path defined on the full real line to be lifted even when only its
unit-time segment is known to stay in the physical half-plane. -/
def positiveRadiusExtension (m r : ℝ) := m+Real.smoothTransition ((r-m)/m)*(r-m)

/-- The radial extension is smooth and globally positive, and is the
identity for r at least 2m. -/
theorem positive_radius_extension_laws {m : ℝ} (hm : 0<m) :
    ContDiff ℝ ∞ (positiveRadiusExtension m) ∧ (∀ r,0<positiveRadiusExtension m r) ∧
    ∀ r,2*m≤r → positiveRadiusExtension m r=r := by
  refine ⟨contDiff_const.add ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const m)).mul
    (contDiff_id.sub contDiff_const)),fun r=>?_,fun r h=>?_⟩
  · by_cases h : r≤m
    · simpa [positiveRadiusExtension,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le)] using hm
    · exact add_pos_of_pos_of_nonneg hm (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge h)))
  · have one : 1≤(r-m)/m:=(le_div_iff₀ hm).2 (by linarith)
    simp [positiveRadiusExtension,Real.smoothTransition.one_of_one_le one]

/-- Any C¹ physical path that stays in positive radius on the closed unit
interval has a globally C¹ source representative agreeing in a neighborhood
of each time of that interval, endpoints included. -/
theorem rotation_lift_arc {P Q : ℝ × ℝ → ℝ × ℝ} (inv : ∀ y : ℝ × ℝ,0<y.1 → P (Q y)=y ∧ AnalyticAt ℝ Q y)
    (f : ℝ → ℝ × ℝ) (reg : ContDiff ℝ 1 f) (inside : ∀ t∈Icc (0:ℝ) 1,0<(f t).1) :
    ∃ h : ℝ → ℝ × ℝ,ContDiff ℝ 1 h ∧ ∀ t∈Icc (0:ℝ) 1,(P ∘ h) =ᶠ[𝓝 t] f := by
  have ct:=reg.continuous.fst
  obtain ⟨u,hu,least⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) ct.continuousOn
  let m:=(f u).1/3
  have pos : 0<m:=by dsimp [m];linarith [inside u hu]
  obtain ⟨smooth,positive,same⟩:=positive_radius_extension_laws pos
  let k:=fun t=>(positiveRadiusExtension m (f t).1,(f t).2)
  have ck : ContDiff ℝ 1 k:=((smooth.of_le (by simp)).comp (contDiff_fst.comp reg)).prodMk (contDiff_snd.comp reg)
  refine ⟨Q ∘ k,contDiff_iff_contDiffAt.mpr (fun t=>(inv (k t) (positive _)).2.contDiffAt.comp t ck.contDiffAt),fun t ht=>?_⟩
  have ge : 2*m<(f t).1:=by have lu : (f u).1≤(f t).1:=least ht;dsimp [m];linarith [inside u hu]
  filter_upwards [ct.continuousAt (Ioi_mem_nhds ge)] with v hv
  change P (Q (k v))=f v
  rw [(inv (k v) (positive _)).1];exact Prod.ext (same _ hv.le) rfl
end
end Ericksen.OneTwist
