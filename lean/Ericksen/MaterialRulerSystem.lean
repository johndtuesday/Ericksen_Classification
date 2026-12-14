import Ericksen.MaterialRulerRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At physical scale one the rate matrix is the actual inverse derivative
throughout a spatial neighborhood of the marked frame. -/
theorem material_inverse_matrix_germ {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ z in 𝓝 (0:V),inverseMatrix d (f.unitReadings z)=jac (inverseCoord f.chart) (f.point+z) := by
  let ψ:=inverseCoord f.chart
  let H:=fun z : V=>f.point+z
  have dH (z : V) : HasFDerivAt H (ContinuousLinearMap.id ℝ V) z:=(hasFDerivAt_id z).const_add _
  have ct : Tendsto H (𝓝 0) (𝓝 f.point):=by simpa [H] using (dH 0).continuousAt.tendsto
  have mem:=ct.eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))
  have eq : inverseProjection ∘ f.unitReadings=fun z=>ψ (H z)-ψ f.point:=by funext z;simp [BasedFrame.unitReadings,chartReading,H,ψ,inverseProjection]
  filter_upwards [(f.unit_reading_germ pos inj (le_refl _)).2,mem] with z law inT
  have dn : DifferentiableAt ℝ ψ (H z):=(f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds inT)).differentiableAt (by simp)
  have q:=inverseProjection.hasFDerivAt.comp z law.1.hasFDerivAt
  rw [eq] at q
  have iden:=q.unique (((dn.hasFDerivAt.comp z (dH z)).sub_const (ψ f.point)))
  funext i j
  have rr:=DFunLike.congr_fun iden (basisVector j)
  change inverseProjection (fderiv ℝ f.unitReadings z (basisVector j))=fderiv ℝ ψ (H z) (basisVector j) at rr
  rw [law.2 j] at rr
  rw [material_inverse_rate_entry];exact congrFun rr i

/-- Read the original state at the image of a material offset and carry the
spatial displacement from the mark as an additional block. -/
def materialReadings {d} (f : BasedFrame d) (x : V) : RulerData × V :=
  let G:=placed f.chart (f.chart.base.coords+x)-f.point
  (f.unitReadings G,G)

/-- The actual forward placement and the full spatial readings solve the
material Cartesian system as germs. Bounded brackets put the augmented
initial state in the same compact band times a singleton. -/
theorem material_reading_germ {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {M : ℝ} (bound : ‖brackets f.state‖≤M) :
    materialReadings f 0∈boundedBasedData d M ×ˢ ({0}:Set V) ∧
      ∀ᶠ x in 𝓝 (0:V),spatialLaw (materialRulerRate d) (materialReadings f) x := by
  let H:=fun x : V=>f.chart.base.coords+x
  let G:=fun x : V=>placed f.chart (H x)-f.point
  have h0 : H 0=f.chart.base.coords:=add_zero _
  have g0 : G 0=0:=by simp [G,h0,show placed f.chart f.chart.base.coords=f.point from rfl]
  have dH (x : V) : HasFDerivAt H (ContinuousLinearMap.id ℝ V) x:=(hasFDerivAt_id x).const_add _
  have smooth (x) (hy : H x∈f.chart.source) : DifferentiableAt ℝ (placed f.chart) (H x):=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hy)).differentiableAt (by simp)
  have dG x (hx : H x∈f.chart.source) : HasFDerivAt G (fderiv ℝ (placed f.chart) (H x)) x:=
    ((smooth x hx).hasFDerivAt.comp x (dH x)).sub_const f.point
  have cp : Tendsto H (𝓝 0) (𝓝 f.chart.base.coords):=h0 ▸ (dH 0).continuousAt.tendsto
  have ct : Tendsto G (𝓝 0) (𝓝 0):=by simpa only [g0] using (dG 0 (h0.symm ▸ f.chart.hasBase)).continuousAt.tendsto
  have read:=f.unit_reading_germ pos inj bound
  refine ⟨?_,?_⟩
  · change (f.unitReadings (G 0),G 0)∈_;simpa only [g0,mem_prod,mem_singleton_iff,and_true] using read.1
  have placed0 : placed f.chart (H 0)=f.point:=by rw [h0];rfl
  have atP : Tendsto (fun x=>placed f.chart (H x)) (𝓝 0) (𝓝 f.point):=placed0 ▸ ((smooth 0 (h0.symm ▸ f.chart.hasBase)).continuousAt.tendsto.comp (dH 0).continuousAt.tendsto)
  filter_upwards [ct.eventually read.2,ct.eventually (material_inverse_matrix_germ f pos inj),
    atP.eventually (inverse_strain_germ f.chart f.inc.1),cp.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with x law eq volume hx
  have iden : f.point+G x=placed f.chart (H x):=by dsimp [G];abel
  rw [iden] at eq
  have inv:=chart_forward_inverse_matrix f.chart (f.chart.mapsTo _ hx)
  change jac (placed f.chart) (inverseCoord f.chart (placed f.chart (H x)))*jac (inverseCoord f.chart) (placed f.chart (H x))=1 at inv
  rw [show inverseCoord f.chart (placed f.chart (H x))=H x from congrArg Material.coords (f.chart.leftInv _ hx)] at inv
  have adj : (inverseMatrix d (f.unitReadings (G x))).adjugate=jac (placed f.chart) (H x):=eq ▸ (forward_eq_adjugate inv volume.1).symm
  have dp:=((law.1.hasFDerivAt.comp x (dG x hx)).prodMk (dG x hx))
  refine ⟨dp.differentiableAt,?_⟩
  intro i
  let w:=fderiv ℝ (placed f.chart) (H x) (basisVector i)
  have col : (fun j=>(inverseMatrix d (f.unitReadings (G x))).adjugate j i)=w:=by rw [adj];rfl
  have split : w=∑ j,w j • basisVector j:=by funext k;simp [Finset.sum_apply,basisVector]
  change fderiv ℝ (fun y=>((f.unitReadings ∘ G) y,G y)) x (basisVector i)=_
  rw [dp.fderiv]
  change (fderiv ℝ f.unitReadings (G x) w,w)=(∑ j,(inverseMatrix d (f.unitReadings (G x))).adjugate j i • cartesianRate d j (f.unitReadings (G x)),fun j=>(inverseMatrix d (f.unitReadings (G x))).adjugate j i)
  rw [show (∑ j,(inverseMatrix d (f.unitReadings (G x))).adjugate j i • cartesianRate d j (f.unitReadings (G x)))=∑ j,w j • cartesianRate d j (f.unitReadings (G x)) from
    Finset.sum_congr rfl fun j _=>congrArg (fun k : ℝ=>k • _) (congrFun col j),col]
  exact Prod.ext (by conv_lhs => rw [split,map_sum]; simp only [map_smul,law.2]) rfl

end
end Ericksen.Plane.Dilation
