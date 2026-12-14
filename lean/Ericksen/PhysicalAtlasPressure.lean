import Ericksen.MaterialProjectorPressures
import Ericksen.ConvexTubePressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- Agreement of Cartesian placements as germs identifies their material projector
stresses as germs and hence their full Cartesian force covectors. -/
theorem material_projector_force_germ (d : V) (i : Fin 3) {F G : V→V} {x : V}
    (agree : F =ᶠ[𝓝 x] G) :
    materialProjectorStress d F i =ᶠ[𝓝 x] materialProjectorStress d G i ∧
    forceForm (materialProjectorStress d F i) =ᶠ[𝓝 x] forceForm (materialProjectorStress d G i) := by
  have stress : materialProjectorStress d F i =ᶠ[𝓝 x] materialProjectorStress d G i:=by
    filter_upwards [agree.eventuallyEq_nhds] with y hy
    have jac : chartJac F y=chartJac G y:=by
      ext a b;exact DFunLike.congr_fun ((hy.fun_comp (fun v=>v a)).fderiv_eq (𝕜:=ℝ)) (basisVector b)
    simp only [materialProjectorStress,pullMetric,jac]
  refine ⟨stress,?_⟩
  filter_upwards [stress_div_germ stress] with y eq
  simp only [forceForm,eq]

/-- The actual material projector force is smooth in an open physical chart. -/
theorem material_projector_force_smooth (d : V) (c : Chart) (i : Fin 3) {x : V} (hx : x∈c.source) :
    ContDiffAt ℝ ∞ (forceForm (materialProjectorStress d (placed c) i)) x := by
  unfold forceForm;apply ContDiffAt.sum;intro j _
  apply ContDiffAt.smul _ contDiffAt_const
  exact ContDiffAt.sum (s:=Finset.univ) fun k _=>((material_projector_smooth d c i j k hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

/-- Assemble a single pressure on the entire label space of a coherent physical chart
atlas. The pressure vanishes at the chosen anchor. Its differential is the pullback of
the actual Cartesian projector force at every mark. -/
theorem physical_atlas_pressure {d : V} (m : V→V) (sm : ContDiff ℝ ∞ m) (g : V→BasedFrame d)
    (base : ∀ x,(g x).chart.base.coords=m x)
    (agree : ∀ x,∀ᶠ y in 𝓝 x,placed (g y).chart =ᶠ[𝓝 (m y)] placed (g x).chart)
    (i : Fin 3) (o : V) :
    ∃ P : V→ℝ,P o=0 ∧ ∀ x,HasFDerivAt P
      ((forceForm (materialProjectorStress d (placed (g x).chart) i) (m x)).comp (fderiv ℝ m x)) x := by
  let T:=fun x=>materialProjectorStress d (placed (g x).chart) i
  let A:=fun x=>(forceForm (T x) (m x)).comp (fderiv ℝ m x)
  have germ (x : V) : A =ᶠ[𝓝 x] fun y=>(forceForm (T x) (m y)).comp (fderiv ℝ m y):=by
    filter_upwards [agree x] with y hy
    exact congrArg (fun L : V →L[ℝ] ℝ=>L.comp (fderiv ℝ m y)) (material_projector_force_germ d i hy).2.self_of_nhds
  have reg (x : V) : ContDiffAt ℝ 1 A x:=by
    have hx : m x∈(g x).chart.source:=base x ▸ (g x).chart.hasBase
    have ca:=(material_projector_force_smooth d (g x).chart i hx).comp x sm.contDiffAt
    exact ((ca.of_le (by simp : (1:WithTop ℕ∞)≤∞)).clm_comp ((sm.fderiv_right (m:=1) (by decide)).contDiffAt)).congr_of_eventuallyEq (germ x)
  have prim (x : V) : ∃ p : V→ℝ,∀ᶠ y in 𝓝 x,HasFDerivAt p (A y) y:=by
    obtain ⟨p,bal⟩:=material_projector_pressure (g x).chart (g x).inc d i
    have dp:=(pressure_iff_primitive _ _ _).mp bal
    rw [base x] at dp
    refine ⟨p ∘ m,?_⟩
    filter_upwards [germ x,sm.continuous.continuousAt.eventually dp] with y hy dy
    rw [hy];exact dy.comp y (sm.differentiable (by simp) y).hasFDerivAt
  obtain ⟨zero,dP⟩:=convex_tube_pressure univ isOpen_univ convex_univ A (fun x _=>reg x) (fun x _=>prim x) (o:=o) (mem_univ _)
  exact ⟨_,zero,fun x=>dP x (mem_univ _)⟩

end
end Ericksen.Plane.Dilation
