import Ericksen.MetricPressure
import Ericksen.TranslationShear

namespace Ericksen.Phase
noncomputable section
open Set Filter Topology Local Frame Cartesian Matrix Compatibility

/-- At a material point the pressure differential for the Gram tensor, after
subtracting the Gram energy, is the pullback of the spatial strain force. -/
theorem material_force_pullback (c : Chart) {x : V} (hx : x∈c.source)
    (vol : ∀ᶠ z in 𝓝 x,(gradient c.place z).det=1) (p : V → ℝ) (dp : DifferentiableAt ℝ p x)
    (bal : ∀ k,divergence (pullMetric (placed c)) x k=fderiv ℝ p x (basisVector k)) :
    HasFDerivAt (fun u => p u-gramEnergy (placed c) u)
      ((axisForm (divergence (spatialB c) (placed c x))).comp (fderiv ℝ (placed c) x)) x := by
  let f := placed c
  let b := divergence (spatialB c) (f x)
  have reg : ContDiffAt ℝ 2 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have en := gramEnergy_differentiableAt reg
  let D := fderiv ℝ p x-fderiv ℝ (gramEnergy f) x
  let L := (axisForm b).comp (fderiv ℝ f x)
  have single (k) : D (basisVector k)=L (basisVector k) := by
    change fderiv ℝ p x (basisVector k)-fderiv ℝ (gramEnergy f) x (basisVector k)=axisForm b (fderiv ℝ f x (basisVector k))
    rw [←bal k,gram_divergence reg k,axisForm_apply]
    have j := chartJac_eq (reg.differentiableAt (by norm_num))
    have lap (i) : vectorDiv (fun z => chartJac f z i) x=b i := placement_laplacian c hx vol i
    simp only [lap,j,partialD,add_sub_cancel_left]
    change (∑ i, jac f x i k*b i)=∑ i,b i*fderiv ℝ f x (basisVector k) i
    apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  have eq : D=L := by
    ext v
    rw [← basis_sum v,map_sum,map_sum]; simp only [map_smul,single]
  exact (dp.hasFDerivAt.sub en.hasFDerivAt).congr_fderiv eq

/-- Converse to material_metric_pressure on the actual isochoric chart. A
material Gram pressure recovers the spatial B-pressure by subtracting the
Gram energy and composing with the actual inverse. -/
theorem spatial_pressure_of_material (c : Chart) (iso : isochoric c) (p : V → ℝ)
    (bal : pressureBalances (pullMetric (placed c)) p c.base.coords) :
    pressureBalances (spatialB c) (fun y => p (inverseCoord c y)-gramEnergy (placed c) (inverseCoord c y))
      (placed c c.base.coords) := by
  let f := placed c
  let ψ := inverseCoord c
  let o := f c.base.coords
  have ix : ψ o=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have dif (z) (hz : z∈c.target) : DifferentiableAt ℝ ψ z :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp)
  have ht : o∈c.target := c.mapsTo _ c.hasBase
  have back : Tendsto ψ (𝓝 o) (𝓝 c.base.coords) := ix ▸ (dif _ ht).continuousAt.tendsto
  obtain ⟨N,op,n,sub,volume⟩ := iso
  filter_upwards [c.openTarget.mem_nhds ht,back.eventually bal,back.eventually (op.mem_nhds n)] with y hy hp hn
  have vol : ∀ᶠ u in 𝓝 (ψ y),(gradient c.place u).det=1 := Filter.mem_of_superset (op.mem_nhds hn) volume
  have pulled := material_force_pullback c (sub hn) vol p hp.1 hp.2
  have move := pulled.comp y (dif _ hy).hasFDerivAt
  have right : f (ψ y)=y := congrArg Current.coords (c.rightInv _ hy)
  have idGerm : f ∘ ψ =ᶠ[𝓝 y] id := Filter.mem_of_superset (c.openTarget.mem_nhds hy)
    (fun z hz => congrArg Current.coords (c.rightInv _ hz))
  have left := idGerm.fderiv_eq (𝕜:=ℝ)
  have df : DifferentiableAt ℝ f (ψ y) := (c.smooth.contDiffAt (c.openSource.mem_nhds (sub hn))).differentiableAt (by simp)
  rw [fderiv_comp _ df (dif _ hy),fderiv_id] at left
  refine ⟨move.differentiableAt,?_⟩; intro i
  change _=fderiv ℝ ((fun u => p u-gramEnergy f u) ∘ ψ) y (basisVector i)
  rw [move.fderiv]
  change _=axisForm (divergence (spatialB c) (f (ψ y))) (((fderiv ℝ f (ψ y)).comp (fderiv ℝ ψ y)) (basisVector i))
  rw [right,left,ContinuousLinearMap.id_apply,axisForm_apply]; simp [dot,basisVector]

end
end Ericksen.Phase
