import Ericksen.EulerMetricCurrent
import Ericksen.PhysicalMarkedTrace

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Compatibility Cartesian
open scoped ContDiff

private theorem metric_components {f : V → V} {x : V} (df : DifferentiableAt ℝ f x) (i j : Fin 3) :
    pullMetric f x i j=Tilt.derivativeMetric f x (basisVector i) (basisVector j) := by
  rw [pullMetric,chartJac_eq df]
  rfl

/-- The pullback metric of a normalized proper homothety has degree
zero in the Euler direction. A target Killing drift may include translation. -/
theorem normalized_euler_metric_weight (f : V → V) (t : Generator 0) (η : ℝ) {x : V}
    (reg : ContDiffAt ℝ 2 f x)
    (law : ∀ᶠ z in 𝓝 x, fderiv ℝ f z z=f z+η • t.field (f z)) (i j : Fin 3) :
    along id (fun z => pullMetric f z i j) x=0 := by
  let H := fun y : V => y+η • t.field y
  have dt : HasFDerivAt t.field t.rotation (f x) := by
    simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
  have dh : HasFDerivAt H ((ContinuousLinearMap.id ℝ V)+η • t.rotation) (f x) :=
    (hasFDerivAt_id _).add (dt.const_smul η)
  have push : H ∘ f =ᶠ[𝓝 x] fun z => fderiv ℝ f z (id z) := law.mono fun _ h => h.symm
  let u := basisVector i
  let v := basisVector j
  have lie := Tilt.development_lie_reading f id H reg differentiableAt_id dh.differentiableAt push u v
  have eq : (fun z => pullMetric f z i j)=ᶠ[𝓝 x] fun z => Tilt.derivativeMetric f z u v :=
    (reg.eventually (by norm_num)).mono fun z h => metric_components (h.differentiableAt (by norm_num)) i j
  rw [show along id (fun z => pullMetric f z i j) x = along id (fun z => Tilt.derivativeMetric f z u v) x from DFunLike.congr_fun eq.fderiv_eq _]
  simp only [dh.fderiv,fderiv_id,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] at lie
  let U := fderiv ℝ f x u
  let W := fderiv ℝ f x v
  change dotProduct (U+η • t.rotation U) W+dotProduct U (W+η • t.rotation W)=
    along id (fun z => Tilt.derivativeMetric f z u v) x+dotProduct U W+dotProduct U W at lie
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul] at lie
  have sk : dotProduct (t.rotation U) W + dotProduct U (t.rotation W)=0 := t.skew U W
  linear_combination η*sk-lie

/-- Differentiating a degree-zero scalar gives a derivative of degree
minus one. The weight equation is required in a neighborhood. -/
theorem euler_weight_partial (g : V → ℝ) {x : V} (reg : ContDiffAt ℝ 2 g x)
    (weight : along id g =ᶠ[𝓝 x] fun _ => 0) (i : Fin 3) :
    along id (partialD i g) x = -partialD i g x := by
  have h := commutes_on_scalar id (fun _ => basisVector i) g x reg differentiableAt_id (differentiableAt_const _)
  simpa [along,partialD,bracket,weight.fderiv_eq] using h

private theorem metrics_c2 (c : Chart) {x : V} (hx : x∈c.source) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun z => pullMetric (placed c) z i j) x := by
  have sf : ContDiffAt ℝ ∞ (placed c) x := c.smooth.contDiffAt (c.openSource.mem_nhds hx)
  have ent (a b : Fin 3) : ContDiffAt ℝ 2 (fun z => chartJac (placed c) z a b) x :=
    ((contDiffAt_pi.mp sf a).fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  change ContDiffAt ℝ 2 (fun z => ∑ n,chartJac (placed c) z n i*chartJac (placed c) z n j) x
  exact ContDiffAt.sum fun n _ => (ent n i).mul (ent n j)

/-- Closedness of the trace force and the Euler weight of its stress
make the dilation pressure reading stationary in every Cartesian direction. -/
theorem euler_pressure_stationary (T : V → Mat) {x : V}
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun z => T z i j) x)
    (weight : ∀ i j,along id (fun z => T z i j) =ᶠ[𝓝 x] fun _ => 0)
    (closed : ∀ i j,partialD i (fun z => divergence T z j) x=partialD j (fun z => divergence T z i) x) :
    HasFDerivAt (𝕜:=ℝ) (fun z => dot (divergence T z) z) 0 x := by
  let F := divergence T
  have dr (i j : Fin 3) : DifferentiableAt ℝ (partialD j (fun z => T z i j)) x :=
    (((reg i j).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have df (i : Fin 3) : DifferentiableAt ℝ (fun z => F z i) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun j _ => dr i j
  have radial (i : Fin 3) : fderiv ℝ (fun z => F z i) x x= -F x i := by
    change fderiv ℝ (fun z => ∑ j,partialD j (fun a => T a i j) z) x x= -∑ j,_
    rw [fderiv_sum (fun j _ => dr i j),ContinuousLinearMap.sum_apply,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => euler_weight_partial _ (reg i j) (weight i j) j
  have diff : DifferentiableAt ℝ (fun z => dot (F z) z) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun i _ => (df i).mul (differentiableAt_apply i x)
  apply diff.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have col (i : Fin 3) : fderiv ℝ (fun z => dot (F z) z) x (basisVector i)=0 := by
    have prod := Tilt.dot_derivative (fun _ => basisVector i) F id (differentiableAt_pi.mpr df) differentiableAt_id
    change fderiv ℝ (fun z => dot (F z) z) x (basisVector i)=_ at prod
    have mixed : dot (fderiv ℝ F x (basisVector i)) x = fderiv ℝ (fun z => F z i) x x := by
      conv_rhs => rw [←basis_sum x,map_sum]
      simp only [dot,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl; intro j _
      have v := DFunLike.congr_fun ((hasFDerivAt_pi'.mp (differentiableAt_pi.mpr df).hasFDerivAt j).fderiv) (basisVector i)
      change fderiv ℝ _ x _ = fderiv ℝ F x _ j at v
      rw [←v,show fderiv ℝ (fun z => F z j) x (basisVector i)=_ from closed i j,mul_comm,basis_sum]
      rfl
    change _ = dot (fderiv ℝ F x (basisVector i)) x + dot (F x) (fderiv ℝ id x (basisVector i)) at prod
    rw [mixed,radial] at prod
    simpa [dot,basisVector] using prod
  conv_lhs => rw [←basis_sum w,map_sum]
  simp only [map_smul,col,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]

/-- The normalized matched homothety and source pressure balance alone
give local constancy of the Euler contraction of the trace force. -/
theorem normalized_euler_pressure_germ (c : Chart) (t : Generator 0) (η : ℝ) {x : V} (hx : x∈c.source)
    (law : ∀ᶠ z in 𝓝 x,fderiv ℝ (placed c) z z=placed c z+η • t.field (placed c z))
    {p : V → ℝ} (bal : pressureBalances (pullMetric (placed c)) p x) :
    (fun z => dot (divergence (pullMetric (placed c)) z) z) =ᶠ[𝓝 x]
      fun _ => dot (divergence (pullMetric (placed c)) x) x := by
  let T := pullMetric (placed c)
  let u := fun z => dot (divergence T z) z
  have wt : ∀ᶠ y in 𝓝 x,∀ i j,along id (fun z => T z i j) y=0 := by
    filter_upwards [c.openSource.mem_nhds hx,eventually_eventually_nhds.mpr law] with y hy hl i j
    exact normalized_euler_metric_weight _ _ _ ((c.smooth.contDiffAt (c.openSource.mem_nhds hy)).of_le (by decide)) hl i j
  have flat : ∀ᶠ y in 𝓝 x, HasFDerivAt (𝕜:=ℝ) u 0 y := by
    filter_upwards [c.openSource.mem_nhds hx,eventually_eventually_nhds.mpr wt,eventually_eventually_nhds.mpr bal] with y hy w b
    exact euler_pressure_stationary T (metrics_c2 c hy) (fun i j => w.mono fun _ h => h i j) (Tilt.source_metric_closed_of_pressure c hy b)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp flat
  have atx := Metric.mem_ball_self (x:=x) hr
  filter_upwards [Metric.isOpen_ball.mem_nhds atx] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (fun z hz => (sub hz).differentiableAt.differentiableWithinAt) (fun {z} hz => (sub hz).fderiv) hy atx

/-- Under the physical based-frame spectrum and incompressibility
hypotheses the squared target norm has constant Cartesian Laplacian as a germ. -/
theorem based_homogeneous_norm_poisson {d : V} (a : BasedFrame d) (s t : Generator 0) (η : ℝ)
    (rot : ∀ᶠ z in 𝓝 a.chart.base.coords,fderiv ℝ (placed a.chart) z (s.field z)=t.field (placed a.chart z))
    (law : ∀ᶠ z in 𝓝 a.chart.base.coords,fderiv ℝ (placed a.chart) z z=placed a.chart z+η • t.field (placed a.chart z)) :
    ∃ K : ℝ,shearLaplacian (fun z => dot (placed a.chart z) (placed a.chart z)) =ᶠ[𝓝 a.chart.base.coords] fun _ => K := by
  let c := a.chart; let f := placed c; let x := c.base.coords
  have src : ∀ᶠ z in 𝓝 x,z∈c.source := c.openSource.mem_nhds c.hasBase
  have sm (z : V) (hz : z∈c.source) : ContDiffAt ℝ 2 f z := (c.smooth.contDiffAt (c.openSource.mem_nhds hz)).of_le (by decide)
  obtain ⟨p,_,bp,_⟩ := metric_pressures_of_incompressible c a.inc
  have dr := normalized_euler_pressure_germ c t η c.hasBase law bp
  have dk := forceSlope_germ s t f (sm _ c.hasBase) ((src.and rot).mono fun z h => ⟨(sm z h.1).differentiableAt (by norm_num),h.2⟩) bp
  have spatial : ∀ᶠ y in 𝓝 a.point,(spatialB c y).trace=(diagonal d).trace := by
    filter_upwards [a.frame] with y h
    rw [h.2.2.1]; exact OrbitPair.trace_orthogonal _ _ h.2.1
  have fixed : ∀ᶠ z in 𝓝 x,(pullMetric f z).trace=(diagonal d).trace := by
    filter_upwards [src,(sm _ c.hasBase).continuousAt.eventually spatial] with z hz h
    change (let J := gradient c.place (c.inverse (c.place ⟨z⟩)).coords; J*J.transpose).trace=_ at h
    rw [c.leftInv _ hz] at h
    rw [pullMetric,chartJac_eq (sm z hz |>.differentiableAt (by norm_num)),trace_mul_comm]
    exact h
  refine ⟨2*(dot (divergence (pullMetric f) x) x+(diagonal d).trace-η*forceSlope f s x),?_⟩
  filter_upwards [src,eventually_eventually_nhds.mpr rot,eventually_eventually_nhds.mpr law,dr,dk,fixed] with z hz hr he h1 h2 h3
  rw [homogeneous_cartesian_norm_laplacian f s t η z (sm z hz) hr he,h1,h2,h3]

end
end Ericksen.Plane
