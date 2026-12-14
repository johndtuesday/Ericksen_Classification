import Ericksen.IsospectralMetricJet

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The invariant pair as a Cartesian observation of the material strain. -/
def materialRankMap (T : V → Mat) (p x : V) := (coneReading T p x,(coneSpeed T p x)^2)

/-- The intrinsic rank coordinates are twice differentiable away from the
center and angular critical points if the strain entries have that regularity. -/
theorem material_rank_smooth (T : V → Mat) (p x : V)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    ContDiffAt ℝ 2 (materialRankMap T p) x := by
  have h:=cone_frame_regular T p x hr hv reg
  exact h.1.prodMk (h.2.2.1.pow 2)

/-- With affine Poisson constants the entire Cartesian pullback strain
derivative vanishes at each nearby positive-radius regular value. -/
theorem realized_rank_parallel {d : V} (f : BasedFrame d) (p q : V)
    (eu : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q)
    (pair : realizedPressurePair f p q (2*(diagonal d).trace) (2*(diagonal d).adjugate.trace)) :
    let T:=pullMetric (placed f.chart);let L:=(diagonal d).trace;let K:=(diagonal d).adjugate.trace
    ∀ᶠ x in 𝓝 f.chart.base.coords,0<coneRadius p x → materialRankMap T p x∈regularRankValues L K →
      fderiv ℝ T x=0 := by
  intro T L K
  filter_upwards [eventually_eventually_nhds.mpr (rank_material_invariants f),realized_rank_radial_jet f p q eu pair,pair] with x ms radial laws
  intro hr good
  let B:=coneFrame T p x;let G:=materialSphereGram T p x
  have vv : 0<coneSpeed T p x:=by
    have ps : 0<(coneSpeed T p x)^2:=good.2.1;have nn : 0≤coneSpeed T p x:=Real.sqrt_nonneg _;nlinarith
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr vv
  have coord:=physical_rank_coordinates T p hr B ort
  dsimp only at coord;rw [←pt] at coord
  have col:=radial _ hr B ort pt (coord ▸ good)
  obtain ⟨reg,vol,tr,inv⟩:=ms.self_of_nhds
  have sy (y : V) : (T y).transpose=T y:=by ext;exact pullMetric_symmetric ..
  obtain ⟨_,_,mixed,g10,g20,_,_⟩:=rank_rates_as_entries T p x L K hr vv (cone_pull_metric_regular reg)
    good (sy x) vol tr inv (laws _ hr B ort pt).2.2
  have non : G 1 0≠0:=by change G 1 0=coneSpeed T p x/2 at g10;rw [g10];positivity
  apply ContinuousLinearMap.ext;intro h
  apply rank_isospectral_tensor_jet T x h B ort (pullMetric_diff _ (reg.of_le (by decide))) _ (col h) g20 non mixed
  exact ms.mono fun y H=>⟨sy y,H.2.2.1.trans tr.symm,H.2.2.2.trans inv.symm,H.2.1.trans vol.symm⟩

/-- A differentiable Cartesian strain with vanishing derivative on a germ
is constant on a ball and the original placement agrees there with an
orientation-preserving affine map at the rebased material point. -/
theorem affine_of_parallel_germ (c : Chart) (x : V) (hx : x∈c.source)
    (flat : ∀ᶠ y in 𝓝 x,fderiv ℝ (pullMetric (placed c)) y=0) : affinePositive (c.rebase x hx) := by
  let T:=pullMetric (placed c)
  apply affine_of_constant_gram (c.rebase x hx) (M:=T x)
  change T =ᶠ[𝓝 x] fun _=>T x
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (flat.and (c.openSource.mem_nhds hx))
  have diff (y : V) (hy : y∈Metric.ball x r) := pullMetric_diff (placed c)
    ((c.smooth.contDiffAt (c.openSource.mem_nhds (sub hy).2)).of_le (by decide))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  ext i j
  apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (f:=fun z=>T z i j) (fun z hz=>(diff z hz i j).differentiableWithinAt) _ hy (Metric.mem_ball_self hr)
  intro z hz
  apply ContinuousLinearMap.ext;intro w
  have flatZ:=DFunLike.congr_fun (sub hz).1 w
  rw [rank_tensor_fderiv (diff z hz)] at flatZ
  exact congrArg (fun A : Mat=>A i j) flatZ

end
end Ericksen.Plane.Dilation
