import Ericksen.NeoHookeanInteriorData
import Ericksen.AnalyticCoordinatePrimitive

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
noncomputable section

/-- The outstanding interior theorem, specialized to this polynomial mixed
system but quantified over arbitrary finite-regularity solutions. -/
def mixedInteriorRegularity : Prop :=
  ∀ (F : V→V) (P : V→ℝ) (x : V), ContDiffAt ℝ 3 F x → ContDiffAt ℝ 2 P x →
    (∀ᶠ y in 𝓝 x,mixedResidual (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0)) →
    AnalyticAt ℝ F x

/-- The material pressure inherits analyticity from an analytic placement
and one balancing pressure. This conclusion uses the measured gradient and
an analytic primitive, independently of interior elliptic regularity. -/
theorem analytic_material_pressure (c : Chart) (p : V→ℝ) (iso : isochoric c)
    (bal : pressureBalances (spatialB c) p (placed c c.base.coords))
    (an : AnalyticAt ℝ (placed c) c.base.coords) : AnalyticAt ℝ (p ∘ placed c) c.base.coords := by
  let F:=placed c
  let Z (i : Fin 3) (x : V):=((chartJac F x).transpose.mulVec (placementLaplacian F x)) i
  have d {f : V→ℝ} {x : V} (j : Fin 3) (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (partialD j f) x:=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector j)).analyticAt _).comp h.fderiv
  have entry (k : Fin 3) : AnalyticAt ℝ (fun x=>F x k) c.base.coords:=((ContinuousLinearMap.proj k : V→L[ℝ]ℝ).analyticAt _).comp an
  apply OneTwist.analytic_coordinate_primitive (a:=Z)
  · intro i
    exact Finset.univ.analyticAt_sum fun k _=>(d i (entry k)).mul (Finset.univ.analyticAt_sum fun j _=>d j (d j (entry k)))
  · filter_upwards [pulled_pressure_laplacian c p iso bal] with y ⟨sm,_,grad⟩
    refine ⟨sm.differentiableAt (by simp),fun v=>?_⟩
    conv_lhs => arg 2;rw [←basis_sum v]
    rw [map_sum];apply Finset.sum_congr rfl;intro j _
    rw [map_smul];exact congrArg (v j * ·) (congrFun grad j)

/-- The specialized interior theorem is sufficient for the actual placement,
its inverse at the corresponding spatial mark, and the material pressure.
No analytic regularity axiom is introduced. -/
theorem physical_analytic_return (interior : mixedInteriorRegularity) (c : Chart) (p : V→ℝ)
    (iso : isochoric c) (bal : pressureBalances (spatialB c) p (placed c c.base.coords)) :
    AnalyticAt ℝ (placed c) c.base.coords ∧ AnalyticAt ℝ (inverseCoord c) (placed c c.base.coords) ∧
    AnalyticAt ℝ (p ∘ placed c) c.base.coords := by
  have eq:=(physical_mixed_interior c p iso bal).1
  have an:=interior _ _ _ eq.self_of_nhds.1 eq.self_of_nhds.2.1 (eq.mono fun _ j=>j.2.2.1)
  refine ⟨an,?_,analytic_material_pressure c p iso bal an⟩
  exact chart_image_analytic c (singleton_subset_iff.mpr c.hasBase)
    (fun x (hx : x=c.base.coords)=>hx ▸ an) _ ⟨_,rfl,rfl⟩

end
end Ericksen.Variable
