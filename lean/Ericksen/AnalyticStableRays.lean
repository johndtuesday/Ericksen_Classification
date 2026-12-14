import Ericksen.PhysicalStableConvergence
import Ericksen.StableAmbientCoordinates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Set Local Frame Cartesian Compatibility
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def stableExteriorRay (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b : Y) (r : ℝ) : X×Y :=
  (r⁻¹ • a,(r^2)⁻¹ • (b+Real.log r • Q a a))

theorem stableExteriorRay_tendsto (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b : Y) :
    Tendsto (stableExteriorRay Q a b) atTop (𝓝 0) := by
  have i : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have i2 : Tendsto (fun r : ℝ => (r^2)⁻¹) atTop (𝓝 0) := by simpa [inv_pow] using i.pow 2
  have log := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have log2 : Tendsto (fun r : ℝ => (r^2)⁻¹*Real.log r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,id_eq,pow_two,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using i.mul log
  have f : Tendsto (fun r : ℝ => r⁻¹ • a) atTop (𝓝 0) := by simpa using i.smul (tendsto_const_nhds (x:=a))
  have s : Tendsto (fun r : ℝ => (r^2)⁻¹ • b + ((r^2)⁻¹*Real.log r) • Q a a) atTop (𝓝 0) := by
    simpa using (i2.smul (tendsto_const_nhds (x:=b))).add (log2.smul (tendsto_const_nhds (x:=Q a a)))
  change Tendsto (fun r : ℝ => (r⁻¹ • a,(r^2)⁻¹ • (b+Real.log r • Q a a))) atTop (𝓝 0)
  simpa only [smul_add,smul_smul] using f.prodMk_nhds s

theorem stableExteriorRay_deriv (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b : Y) {r : ℝ} (hr : 0<r) :
    let u := stableExteriorRay Q a b r
    HasDerivAt (stableExteriorRay Q a b) (r⁻¹ • (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) r := by
  obtain ⟨x,y⟩ := stable_radius_formula_solves Q a b hr
  exact x.prodMk y

/-- Every amplitude pair generates an exterior solution of the free radial ODE, with the chosen
normal chart as parametrization and the cylinder as its limit. -/
theorem analytic_exterior_rays [CompleteSpace E] {F : X×Y → E} {R : E → E} (Q : X →L[ℝ] X →L[ℝ] Y)
    (ana : AnalyticAt ℝ F 0) (mark : F 0=0)
    (inv : ∀ᶠ u : X×Y in 𝓝 0,fderiv ℝ F u (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)=R (F u))
    (a : X) (b : Y) :
    let z := fun r => F (stableExteriorRay Q a b r)
    Tendsto z atTop (𝓝 0) ∧ ∀ᶠ r in atTop, HasDerivAt z (r⁻¹ • R (z r)) r := by
  intro z
  have lim := stableExteriorRay_tendsto Q a b
  refine ⟨(mark ▸ ana.continuousAt.tendsto).comp lim,?_⟩
  filter_upwards [lim ana.eventually_analyticAt,lim inv,eventually_gt_atTop (0:ℝ)] with r ha hi hr
  let v := stableExteriorRay Q a b r
  change fderiv ℝ F v (-v.1,(-2:ℝ) • v.2+Q v.1 v.1)=R (F v) at hi
  have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt r (stableExteriorRay_deriv Q a b hr)
  simpa only [map_smul,hi,z,Function.comp_def,v] using h

set_option maxHeartbeats 3200000 in
/-- Existence of an embedded local stable graph at the physical cylinder, together with its
outgoing normal-form trajectories. The velocity in the conclusion is the free chart field. -/
theorem physical_embedded_stable_rays {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A),
      AnalyticAt ℝ F 0 ∧ F 0=0 ∧ (∀ u : stableDomain A, fderiv ℝ F 0 u=u.1.val+u.2.val) ∧
      (∀ᶠ u in 𝓝 0, fderiv ℝ F u (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)=R (F u)) ∧
      (∃ U∈𝓝 (0:stableDomain A),Set.InjOn F U) ∧ ∀ (α : slowSpace A) (β : fastSpace A),
        let z := fun r => F (stableExteriorRay Q α β r)
        Tendsto z atTop (𝓝 0) ∧ ∀ᶠ r in atTop,HasDerivAt z (r⁻¹ • R (z r)) r := by
  intro A R
  obtain ⟨F,Q,ana,mark,tangent,inv⟩ := physical_analytic_stable_chart pos inj mem block mix rf zf C
  have split : radialSplit A := fun u => (physical_mixed_tangent_modes pos inj mem block mix rf zf u).2.2
  obtain ⟨_,_,_,_,loc⟩ := extendedStable_local_coordinates A split ana mark tangent
  exact ⟨F,Q,ana,mark,tangent,inv,loc,analytic_exterior_rays Q ana mark inv⟩
end
end Ericksen.Plane.CylinderModes
