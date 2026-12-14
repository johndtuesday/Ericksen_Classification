import Ericksen.ExteriorTailCompactness
import Ericksen.ScaledMeridianFrame

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Cartesian Frame Compatibility Matrix

/-- The screw pushed forward under division of both Cartesian configurations
by the same length. Angular rates are retained at every finite radius. -/
def scaledScrew (g : Generator 0) (r : ℝ) : Generator 0 :=
  {g with translation:=r⁻¹ • g.translation}

theorem scaledScrew_field (g : Generator 0) {r : ℝ} (hr : r≠0) (x : V) :
    (scaledScrew g r).field x=r⁻¹ • g.field (r • x) := by
  simp [scaledScrew,Generator.field,smul_add,map_smul,inv_smul_smul₀ hr]

theorem dilationFrame_point {d : V} (g : BasedFrame d) {r : ℝ} (hr : r≠0) :
    (dilationFrame g r hr).point=r⁻¹ • g.point := by
  change r⁻¹ • placed g.chart (r • r⁻¹ • g.chart.base.coords)=_
  rw [smul_inv_smul₀ hr]; rfl

/-- The Cartesian push equation holds as a germ on the dilated physical
chart for the two pushed screws. -/
theorem dilationFrame_match {d : V} (g : BasedFrame d) {r : ℝ} (hr : r≠0)
    (s t : Generator 0) (p : forwardMatch g s t) :
    forwardMatch (dilationFrame g r hr) (scaledScrew s r) (scaledScrew t r) := by
  let F:=placed g.chart
  have cv : Tendsto (fun x:V=>r • x) (𝓝 (r⁻¹ • g.chart.base.coords)) (𝓝 g.chart.base.coords):=by
    simpa only [smul_inv_smul₀ hr] using (continuous_const.smul continuous_id : Continuous (fun x:V=>r • x)).continuousAt
      (x:=r⁻¹ • g.chart.base.coords) |>.tendsto
  filter_upwards [cv.eventually p] with x hx
  change fderiv ℝ (dilationConjugate r F) x ((scaledScrew s r).field x)=
    (scaledScrew t r).field (r⁻¹ • F (r • x))
  rw [dilation_conjugate_derivative r hr,scaledScrew_field _ hr,scaledScrew_field _ hr,
    smul_inv_smul₀ hr,map_smul]; exact congrArg (r⁻¹ • ·) hx

/-- The signed vector of measured brackets transforms by the dilation
radius, including when the original bracket vanishes. -/
theorem dilationFrame_brackets {d : V} (g : BasedFrame d) {r : ℝ} (hr : r≠0) :
    brackets (dilationFrame g r hr).state=r • brackets g.state := by
  let e:=eigenFrame d g.axes
  have mark (h : BasedFrame d) : brackets h.state=measured (eigenFrame d h.axes) d h.point:=by
    funext i; simp [BasedFrame.state,brackets,into17,into15,state17,state15]
  have der (F : V → V) (y v : V) : fderiv ℝ (fun x=>F (r • x)) y v=r • fderiv ℝ F (r • y) v:=by
    let L:=dilationEquiv (n:=3) r hr
    change fderiv ℝ (F ∘ L) y v=_
    rw [L.comp_right_fderiv]; exact map_smul (fderiv ℝ F (r • y)) r v
  let y:=(dilationFrame g r hr).point
  have base : r • y=g.point:=by rw [show y=r⁻¹ • g.point from dilationFrame_point g hr,smul_inv_smul₀ hr]
  have bracketEq (i j) : bracket (fun x=>e i (r • x)) (fun x=>e j (r • x)) y=r • bracket (e i) (e j) g.point:=by
    simp only [bracket,der,base,smul_sub]
  rw [mark,mark]
  funext k
  let p:=unpack (m:=3) (n:=3) k
  change dot (bracket (fun x=>e (lo p.1) (r • x)) (fun x=>e (hi p.1) (r • x)) y) (e p.2 (r • y))/d p.2=
    r*(dot (bracket (e (lo p.1)) (e (hi p.1)) g.point) (e p.2 g.point)/d p.2)
  rw [bracketEq,base]
  change dotProduct (r • _) _ / _=r*(_/_)
  rw [smul_dotProduct]; change r*dotProduct _ _/_=r*(dotProduct _ _/_); ring

/-- The contraction of the metric divergence with its pushed generator
has exactly the original slope at the corresponding physical point. -/
theorem dilation_force_slope (F : V → V) (g : Generator 0) {r : ℝ} (hr : r≠0) (x : V) :
    forceSlope (dilationConjugate r F) (scaledScrew g r) x=forceSlope F g (r • x) := by
  have metric : pullMetric (dilationConjugate r F)=fun y=>pullMetric F (r • y):=by
    funext y
    have j : chartJac (dilationConjugate r F) y=chartJac F (r • y):=by
      ext i k
      let L:=dilationEquiv (n:=3) r hr
      let H : ℝ ≃L[ℝ] ℝ:=(LinearEquiv.smulOfUnit (M:=ℝ) (Units.mk0 r⁻¹ (inv_ne_zero hr))).toContinuousLinearEquiv
      let f:=fun z:V=>F z i
      change fderiv ℝ (H ∘ (f ∘ L)) y (basisVector k)=_
      rw [H.comp_fderiv,L.comp_right_fderiv]
      change r⁻¹*(fderiv ℝ f (r • y) (r • basisVector k))=fderiv ℝ f (r • y) (basisVector k)
      rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ hr]
    simp only [pullMetric,j]
  have div : divergence (pullMetric (dilationConjugate r F)) x=r • divergence (pullMetric F) (r • x):=by
    rw [metric]; funext i; change (∑ j,fderiv ℝ (fun y=>pullMetric F (r • y) i j) x (basisVector j))=r*(∑ j,fderiv ℝ (fun y=>pullMetric F y i j) (r • x) (basisVector j))
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    exact dilation_pull_derivative (fun y=>pullMetric F y i j) r hr x _
  unfold forceSlope; rw [div,scaledScrew_field _ hr]
  change dotProduct (r • _) (r⁻¹ • _)=_; rw [smul_dotProduct,dotProduct_smul,smul_smul,mul_inv_cancel₀ hr,one_smul]; rfl

/-- Both forward and inverse slope readings on the same dilated physical
chart, with its signed frame and actual base points. -/
theorem dilationFrame_slopes {d : V} (g : BasedFrame d) {r : ℝ} (hr : r≠0) (s t : Generator 0) :
    let h:=dilationFrame g r hr
    forceSlope (placed h.chart) (scaledScrew s r) h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
    forceSlope (inverseCoord h.chart) (scaledScrew t r) h.point=forceSlope (inverseCoord g.chart) t g.point := by
  dsimp only
  constructor
  · change forceSlope (dilationConjugate r _) _ (r⁻¹ • g.chart.base.coords)=_
    rw [dilation_force_slope _ _ hr,smul_inv_smul₀ hr]
  · rw [dilationFrame_point g hr]
    change forceSlope (dilationConjugate r _) _ (r⁻¹ • g.point)=_
    rw [dilation_force_slope _ _ hr,smul_inv_smul₀ hr]

end
end Ericksen.Plane.ScrewExterior
