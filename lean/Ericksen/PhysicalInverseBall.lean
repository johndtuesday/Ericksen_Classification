import Ericksen.FiniteChartGerms

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix

/-- A unit-volume analytic inverse homeomorphism gives a physical chart on
its full image, retaining both exact domains, both maps and the chosen mark. -/
theorem chart_on_inverse_domain (e : PartialHomeomorph V V) {y : V} (hy : y∈e.source)
    (an : AnalyticOnNhd ℝ (e : V → V) e.source)
    (vol : ∀ z∈e.source,(jac (e : V → V) z).det=1) :
    ∃ c : Chart,placed c c.base.coords=y ∧ c.source=e.target ∧ c.target=e.source ∧
      inverseCoord c=e ∧ placed c=e.symm ∧ AnalyticOnNhd ℝ (placed c) c.source := by
  have fa (x) (hx : x∈e.target) : AnalyticAt ℝ e.symm x := by
    have h:=e.map_target hx
    obtain ⟨B,b⟩:=inverse_derivative_equiv (vol _ h)
    exact e.analyticAt_symm hx (an _ h) (i:=B) b.symm
  have ori (x) (hx : x∈e.target) : (jac (e.symm : V → V) x).det=1 := by
    have hz:=e.map_target hx
    have law : e.symm ∘ e =ᶠ[𝓝 (e.symm x)] id :=
      mem_of_superset (e.open_source.mem_nhds hz) fun _ h => e.left_inv h
    have j:=jac_mul_of_inverse_germ _ _ ((fa _ (e.map_source hz)).differentiableAt) (an _ hz).differentiableAt law
    rw [e.right_inv hx] at j
    simpa only [det_mul,vol _ hz,mul_one,det_one] using congrArg Matrix.det j
  let c : Chart := {
    source:=e.target, target:=e.source, openSource:=e.open_target, openTarget:=e.open_source
    base:=⟨e y⟩,hasBase:=e.map_source hy,place:=fun x => ⟨e.symm x.coords⟩,inverse:=fun z => ⟨e z.coords⟩
    mapsTo:=fun _ h => e.map_target h,inverseMapsTo:=fun _ h => e.map_source h
    leftInv:=fun _ h => congrArg Material.mk (e.right_inv h),rightInv:=fun _ h => congrArg Current.mk (e.left_inv h)
    smooth:=fun _ h => (fa _ h).contDiffAt.contDiffWithinAt,smoothInverse:=fun _ h => (an _ h).contDiffAt.contDiffWithinAt
    oriented:=fun _ h => (ori _ h).symm ▸ zero_lt_one }
  exact ⟨c,e.left_inv hy,rfl,rfl,rfl,rfl,fa⟩

/-- Returning normalized Cartesian coordinates to either physical ruler. -/
def dilationHomeomorph (o : V) (δ : ℝ) (nz : δ≠0) : V ≃ₜ V where
  toFun:=undilate o δ
  invFun:=zoomAt o δ
  left_inv:=zoomAt_undilate o nz
  right_inv:=undilate_zoomAt o nz
  continuous_toFun:=continuous_const.add (continuous_const.smul continuous_id)
  continuous_invFun:=continuous_const.smul (continuous_id.sub continuous_const)

/-- An original finite frame has a continuation on the full image of the
chosen normalized ball. Restoring both rulers recovers its marked inverse
germ, and every point of the ball is matched in physical units. -/
theorem restore_finite_chart {d box} {f : BasedFrame d} (ext : AnalyticRulerExtension box f)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : brackets f.state≠0)
    {R : ℝ} (pR : 0<R) (sub : ball (0:V) R⊆box.domain) (e : PartialHomeomorph V V)
    (co : (e : V → V)=inverseProjection ∘ ext.map) (dom : e.source=ball 0 R) :
    ∃ c : Chart,ChartAgreement c f.chart ∧ IsPreconnected c.source ∧ AnalyticOnNhd ℝ (placed c) c.source ∧
      ∀ z∈ball (0:V) R,
        undilate (inverseCoord f.chart f.point) f.scale (inverseProjection (ext.map z))∈c.source ∧
        placed c (undilate (inverseCoord f.chart f.point) f.scale (inverseProjection (ext.map z)))=
          undilate f.point f.scale z := by
  let δ:=f.scale
  let o:=inverseCoord f.chart f.point
  have nonzero : δ≠0:=inv_ne_zero (norm_ne_zero_iff.mpr nz)
  let S:=dilationHomeomorph o δ nonzero
  let T:=dilationHomeomorph f.point δ nonzero
  let P:=(T.symm.toPartialHomeomorph.trans e).trans S.toPartialHomeomorph
  have domain : P.source=T.symm ⁻¹' ball 0 R := by
    simp only [P,PartialHomeomorph.trans_source,Homeomorph.toPartialHomeomorph_source,
      preimage_univ,inter_univ,univ_inter,dom]; rfl
  have member (z : V) (hz : z∈ball (0:V) R) : T z∈P.source := by rw [domain]; change T.symm (T z)∈ball 0 R; rwa [T.symm_apply_apply]
  have zbase : T 0=f.point:=by change f.point+δ • 0=_; simp
  have bind : f.point∈P.source:=zbase ▸ member 0 (mem_ball_self pR)
  have regT (w : V) : AnalyticAt ℝ (T.symm : V → V) w:=analyticAt_const.smul (analyticAt_id.sub analyticAt_const)
  have regS (w : V) : AnalyticAt ℝ (S : V → V) w:=by
    change AnalyticAt ℝ (fun x : V => o+δ • x) w
    exact analyticAt_const.add ((analyticAt_const (v:=δ)).smul (show AnalyticAt ℝ (id : V → V) w from analyticAt_id))
  have ana (w : V) (hw : w∈P.source) : AnalyticAt ℝ P w := by
    rw [domain] at hw
    have hz : T.symm w∈box.domain:=sub hw
    have E : AnalyticAt ℝ (e : V → V) (T.symm w):=co.symm ▸ (inverseProjection.analyticAt _).comp (ext.analytic _ hz)
    exact (regS _).comp (E.comp (regT w))
  have jacob (w : V) (hw : w∈P.source) : (jac (P : V → V) w).det=1 := by
    rw [domain] at hw
    have hz : T.symm w∈box.domain:=sub hw
    have de : DifferentiableAt ℝ (e : V → V) (T.symm w) := co.symm ▸ ((inverseProjection.analyticAt _).comp (ext.analytic _ hz)).differentiableAt
    have dz : HasFDerivAt (T.symm : V → V) (δ⁻¹ • ContinuousLinearMap.id ℝ V) w :=
      ((hasFDerivAt_id w).sub_const f.point).const_smul δ⁻¹
    have ds (v : V) : HasFDerivAt (S : V → V) (δ • ContinuousLinearMap.id ℝ V) v :=
      ((hasFDerivAt_id v).const_smul δ).const_add o
    have dp:= (ds _).comp w (de.hasFDerivAt.comp w dz)
    have same : jac (P : V → V) w=jac (e : V → V) (T.symm w) := by
      ext i j
      change (fderiv ℝ (S ∘ e ∘ T.symm) w (basisVector j)) i=_
      rw [dp.fderiv]; simp [jac,smul_smul,nonzero]
    rw [same,co]; exact finite_inverse_volume ext pos inj nz hz
  obtain ⟨c,mark,src,_,inv,act,an⟩:=chart_on_inverse_domain P bind ana jacob
  have back : Tendsto (T.symm : V → V) (𝓝 f.point) (𝓝 0) := by
    rw [←zbase]; simpa only [T.symm_apply_apply] using (T.symm.continuous.continuousAt (x:=T 0)).tendsto
  have ag : inverseCoord c =ᶠ[𝓝 f.point] inverseCoord f.chart := by
    filter_upwards [back.eventually ext.agrees] with w h
    rw [show inverseCoord c w=_ from congrFun inv w]
    change S (e (T.symm w))=_
    rw [congrFun co (T.symm w)]; change S (inverseProjection (ext.map (T.symm w)))=_
    rw [h]
    change undilate o δ (zoomAt o δ (inverseCoord f.chart (T (T.symm w))))=_
    rw [T.apply_symm_apply,undilate_zoomAt _ nonzero]
  have domImage : P.source=T '' ball (0:V) R := by
    rw [domain]; ext z; constructor
    · intro h; exact ⟨T.symm z,h,T.apply_symm_apply z⟩
    · rintro ⟨y,hy,rfl⟩; simpa only [mem_preimage,T.symm_apply_apply] using hy
  have conn : IsPreconnected P.source:=domImage.symm ▸ (convex_ball (0:V) R).isPreconnected.image _ T.continuous.continuousOn
  refine ⟨c,agreement_of_inverse mark ag,?_,an,?_⟩
  · rw [src,←P.image_source_eq_target]; exact conn.image _ P.continuousOn
  · intro z hz
    have hm:=member z hz
    have val : P (T z)=undilate o δ (inverseProjection (ext.map z)) := by
      change S (e (T.symm (T z)))=_
      rw [T.symm_apply_apply,congrFun co z]; rfl
    refine ⟨src.symm ▸ val ▸ P.map_source hm,?_⟩
    rw [←val,act]; exact P.left_inv hm

end
end Ericksen.Plane
