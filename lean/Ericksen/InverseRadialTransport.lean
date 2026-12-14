import Ericksen.SphericalDirectionMetric

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The inverse Gram has the second fixed trace throughout the spatial germ. -/
theorem inverse_fixed_trace {d : V} (f : BasedFrame d) :
    ∀ᶠ y in 𝓝 f.point,(pullMetric (inverseCoord f.chart) y).trace=(diagonal d).adjugate.trace := by
  filter_upwards [f.frame,inverse_gram_strain_germ f.chart f.inc.1] with y h gram
  rw [gram,h.2.2.1,BlockStress.adjugate_conj _ _ h.2.1]
  exact OrbitPair.trace_orthogonal _ _ h.2.1

/-- At a fixed inverse trace the radial work of the inverse chart is the
radial work of the material adjugate. Both sides use the actual Cartesian
divergence and are evaluated at corresponding points of the placement. -/
theorem inverse_radial_work_transport {d : V} (f : BasedFrame d) (p q : V)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q) :
    ∀ᶠ x in 𝓝 f.chart.base.coords,
      dot (divergence (pullMetric (inverseCoord f.chart)) (placed f.chart x)) (placed f.chart x-q)=
      dot (divergence (fun z=>(pullMetric (placed f.chart) z).adjugate) x) (x-p) := by
  let c:=f.chart
  let F:=placed c
  let g:=inverseCoord c
  let K:=(diagonal d).adjugate.trace
  have trace : ∀ᶠ y in 𝓝 f.point,gramEnergy g y=K/2 := (inverse_fixed_trace f).mono fun y h=>by
    change gramEnergy (inverseCoord f.chart) y=(diagonal d).adjugate.trace/2
    rw [←h];rfl
  have src:=c.openSource.mem_nhds c.hasBase
  have tend:= (c.smooth.contDiffAt src).continuousAt.tendsto
  filter_upwards [src,tend.eventually (eventually_eventually_nhds.mpr trace),tend.eventually (inverse_centered_euler c p q law),
    adjugate_material_laplacians c f.inc.1] with x hx const euler lap
  let y:=F x
  have sm : ContDiffAt ℝ 2 g y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo x hx))).of_le (by decide)
  let L : V:=fun i=>vectorDiv (fun z=>chartJac g z i) y
  have flat (j : Fin 3) : partialD j (gramEnergy g) y=0 := by
    have e : gramEnergy g =ᶠ[𝓝 y] fun _=>K/2 := const
    change fderiv ℝ (gramEnergy g) y _=0;rw [e.fderiv_eq];simp
  have eq : divergence (pullMetric g) y=(chartJac g y).transpose.mulVec L := by
    funext j;rw [gram_divergence sm j,flat,zero_add];rfl
  have atx : (chartJac g y).mulVec (y-q)=x-p := by
    change fderiv ℝ g y (y-q)=g y-p at euler
    rw [chartJac_eq (sm.differentiableAt (by norm_num)),mat_action,euler,show g y=x from congrArg Material.coords (c.leftInv x hx)]
  change dotProduct (divergence (pullMetric g) y) (y-q)=_
  rw [eq,dotProduct_comm, dotProduct_mulVec,vecMul_transpose,dotProduct_comm,atx]
  exact congrArg (fun v : V=>dot v (x-p)) (funext lap).symm

/-- One constant controls the inverse radial work in both rulers. The target
and source neighborhoods contain the original corresponding marks. -/
theorem inverse_common_radial_constant {d : V} (f : BasedFrame d) (p q : V)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q) :
    ∃ k : ℝ,(∀ᶠ y in 𝓝 f.point,dot (divergence (pullMetric (inverseCoord f.chart)) y) (y-q)=k) ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,dot (divergence (fun z=>(pullMetric (placed f.chart) z).adjugate) x) (x-p)=k := by
  obtain ⟨_,Q,_,pressure⟩:=metric_pressures_of_incompressible f.chart f.inc
  obtain ⟨k,eq⟩:=centered_radial_work (reciprocalChart f.chart) q p (inverse_centered_euler f.chart p q law) pressure
  refine ⟨k,eq,?_⟩
  have tend:=(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.tendsto
  filter_upwards [tend.eventually eq,inverse_radial_work_transport f p q law] with x h trans
  exact trans.symm.trans h

end
end Ericksen.Plane.Dilation
