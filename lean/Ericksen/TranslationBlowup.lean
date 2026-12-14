import Ericksen.RealizedLimits
import Ericksen.DevelopedPatch

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local
open scoped ContDiff

def inverseProjection : RulerData →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ RulerColumns V).comp
    ((ContinuousLinearMap.snd ℝ RulerColumns (RulerColumns × V)).comp (ContinuousLinearMap.snd ℝ (Vec 17) _))

def inverseDifferential (d : Vec 3) (X : RulerData) : V →L[ℝ] V :=
  inverseProjection.comp (cartesianDifferential d X)

theorem inverseDifferential_analytic (d : Vec 3) (u : V) :
    AnalyticOnNhd ℝ (fun X => inverseDifferential d X u) univ := by
  intro z _
  have h : AnalyticAt ℝ (fun X => ∑ i, u i • cartesianRate d i X) z :=
    Finset.univ.analyticAt_sum (fun i _ => (analyticAt_const (v := u i)).smul (cartesianRate_analytic d i z trivial))
  have eq (X) : inverseDifferential d X u=inverseProjection (∑ i, u i • cartesianRate d i X) := by
    simp [inverseDifferential,cartesianDifferential,ContinuousLinearMap.sum_apply]
  simp_rw [eq]; exact (inverseProjection.analyticAt _).comp h

private theorem gen_move (g : Generator 0) (p z : V) (δ : ℝ) :
    g.field (p+δ • z)=g.field p+δ • g.rotation z := by simp [Generator.field,map_add,map_smul]; abel

theorem BasedFrame.kill_germ {d} (g : BasedFrame d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (nz : brackets g.state≠0) (s t : Generator 0)
    (matchG : ∀ᶠ x in 𝓝 g.chart.base.coords, fderiv ℝ (Ericksen.Phase.placed g.chart) x (s.field x)=
      t.field (Ericksen.Phase.placed g.chart x)) :
    ∀ᶠ x in 𝓝 (0:V), inverseDifferential d (g.readings x) (t.field g.point+g.scale • t.rotation x)=
      s.field (inverseCoord g.chart g.point)+g.scale • s.rotation (inverseProjection (g.readings x)) := by
  let D := fun x : V => g.point+g.scale • x
  let ψ := inverseCoord g.chart
  have del : g.scale≠0 := inv_ne_zero (norm_ne_zero_iff.mpr nz)
  have dc (x) : HasFDerivAt D (g.scale • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul g.scale).const_add g.point
  have pull : Tendsto D (𝓝 0) (𝓝 g.point) := by simpa [D] using (dc 0).continuousAt.tendsto
  have tgt := g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase)
  have push := Ericksen.Phase.inverse_push_germ g.chart s t matchG
  filter_upwards [g.scaled_cartesian_germ pos inj nz,pull.eventually push,pull.eventually tgt] with x law eq mem
  have dp := (g.chart.smoothInverse.contDiffAt (g.chart.openTarget.mem_nhds mem)).differentiableAt (by simp)
  let F := fun z => g.scale⁻¹ • (ψ (D z)-ψ g.point)
  have chart : inverseProjection ∘ g.readings=F := rfl
  have dl := ((dp.hasFDerivAt.comp x (dc x)).sub_const (ψ g.point)).const_smul g.scale⁻¹
  have dl' := inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw law)
  have dEq : inverseDifferential d (g.readings x)=fderiv ℝ ψ (D x) := by
    have h := dl'.fderiv
    rw [chart] at h
    change fderiv ℝ F x=_ at h
    rw [show fderiv ℝ F x=_ from dl.fderiv] at h
    apply ContinuousLinearMap.ext; intro v
    change inverseProjection.comp (cartesianDifferential d (g.readings x)) v=_
    rw [← h]; simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_smul,inv_mul_cancel₀ del,one_smul]; rfl
  have pt : ψ (D x)=ψ g.point+g.scale • inverseProjection (g.readings x) := by
    change ψ (D x)=ψ g.point+g.scale • g.scale⁻¹ • (ψ (D x)-ψ g.point)
    rw [smul_smul,mul_inv_cancel₀ del,one_smul]; abel
  rw [dEq,← gen_move]
  change fderiv ℝ ψ (D x) (t.field (D x))=_
  rw [eq]; change s.field (ψ (D x))=_; rw [pt,gen_move]

/-- Continue the matching identity on the given analytic extension in normalized
Cartesian coordinates, retaining the physical base values and the scaled rotations. -/
theorem AnalyticRulerExtension.kill_on {d} {b : RulerBox d} {g : BasedFrame d} (a : AnalyticRulerExtension b g)
    (pos : ∀ i, 0<d i) (inj : Function.Injective d) (nz : brackets g.state≠0) (s t : Generator 0)
    (matchG : ∀ᶠ x in 𝓝 g.chart.base.coords, fderiv ℝ (Ericksen.Phase.placed g.chart) x (s.field x)=t.field (Ericksen.Phase.placed g.chart x)) :
    ∀ x∈b.domain, inverseDifferential d (a.map x) (t.field g.point+g.scale • t.rotation x)=
      s.field (inverseCoord g.chart g.point)+g.scale • s.rotation (inverseProjection (a.map x)) := by
  let v := fun x => t.field g.point+g.scale • t.rotation x
  have cv (x) : AnalyticAt ℝ v x := analyticAt_const.add ((analyticAt_const (v := g.scale)).smul (t.rotation.analyticAt x))
  have lhs : AnalyticOnNhd ℝ (fun x => inverseDifferential d (a.map x) (v x)) b.domain := by
    intro x hx
    have split (x) : inverseDifferential d (a.map x) (v x)=
        ∑ i, v x i • inverseDifferential d (a.map x) (basisVector i) := by
      have ex : v x=∑ i, v x i • basisVector i := by ext j; simp [basisVector]
      conv_lhs => rw [ex,map_sum]; simp only [map_smul]
    simp_rw [split]
    exact Finset.univ.analyticAt_sum (fun i _ => (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp (cv x)).smul
      ((inverseDifferential_analytic d _ _ trivial).comp (a.analytic x hx)))
  have rhs : AnalyticOnNhd ℝ (fun x => s.field (inverseCoord g.chart g.point)+g.scale • s.rotation (inverseProjection (a.map x))) b.domain :=
    fun x hx => analyticAt_const.add ((analyticAt_const (v := g.scale)).smul ((s.rotation.analyticAt _).comp ((inverseProjection.analyticAt _).comp (a.analytic x hx))))
  apply lhs.eqOn_of_preconnected_of_eventuallyEq rhs (convex_ball _ _).isPreconnected (mem_ball_self b.flow.time_pos)
  filter_upwards [a.agrees,g.kill_germ pos inj nz s t matchG] with x e h; simpa only [e] using h

/-- On a common realized ball a high-bracket limit intertwines translations.
The finite germs carry the original affine Killing equations. -/
theorem translation_blowup {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d)
    (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) (s t : Generator 0) {u v : V}
    (su : Tendsto (fun n => s.field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u))
    (tv : Tendsto (fun n => t.field (g n).point) atTop (𝓝 v))
    (matchG : ∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)=
      t.field (Ericksen.Phase.placed (g n).chart x)) :
    ∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ rayEndpoint box.flow b) x v=u := by
  let S := rayEndpoint box.flow b
  obtain ⟨_,laws,cvg⟩ := realized_ruler_limit box pos inj g nz a hb lim
  have small : Tendsto (fun n => (g n).scale) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp high
  intro x hx
  have lx : Tendsto (fun n => (a n).map x) atTop (𝓝 (S x)) := (cvg []).tendsto_at hx
  have vi : Tendsto (fun n => t.field (g n).point+(g n).scale • t.rotation x) atTop (𝓝 v) := by
    simpa using tv.add (small.smul (tendsto_const_nhds (x := t.rotation x)))
  have sc := su.add (small.smul (((s.rotation.continuous.comp inverseProjection.continuous).continuousAt.tendsto).comp lx))
  have rhs : Tendsto (fun n => s.field (inverseCoord (g n).chart (g n).point)+(g n).scale • s.rotation (inverseProjection ((a n).map x)))
      atTop (𝓝 u) := by simpa using sc
  have lc : Continuous (fun z : RulerData × V => inverseDifferential d z.1 z.2) := by
    have eq (z : RulerData × V) : inverseDifferential d z.1 z.2=
        ∑ i, z.2 i • inverseDifferential d z.1 (basisVector i) := by
      have h : z.2=∑ i, z.2 i • basisVector i := by ext j; simp [basisVector]
      conv_lhs => rw [h,map_sum]; simp only [map_smul]
    simp_rw [eq]; apply continuous_finset_sum; intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_iff_continuousAt.mpr
      (fun y => (inverseDifferential_analytic d (basisVector i) y trivial).continuousAt)).comp continuous_fst)
  have lhs := lc.continuousAt.tendsto.comp (lx.prodMk_nhds vi)
  have unique := tendsto_nhds_unique lhs (rhs.congr (fun n => ((a n).kill_on pos inj (nz n) s t (matchG n) x hx).symm))
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw (laws x hx))).fderiv]; exact unique

end
end Ericksen.Frame
