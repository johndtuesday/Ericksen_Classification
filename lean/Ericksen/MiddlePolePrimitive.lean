import Ericksen.NullLeafConstants
import Ericksen.PhysicalNullNeighborhood
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Move the physical middle label into the parameter position of the
analytic leaf primitive without freezing its value. -/
def nullMiddleSwap : V →L[ℝ] V :=
  ContinuousLinearMap.pi (![ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 2] : Fin 3 → V →L[ℝ] ℝ)

/-- The middle-label exchange is involutive and interchanges the first two
coordinate readings, with the last spatial direction fixed. -/
theorem null_middle_swap_readings (y : V) :
    nullMiddleSwap (nullMiddleSwap y)=y ∧ nullMiddleSwap (basisVector 0)=basisVector 1 ∧
    nullMiddleSwap (basisVector 1)=basisVector 0 ∧ nullMiddleSwap (basisVector 2)=basisVector 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- Transport the analytic leafwise primitive into the two physical
directions 0 and 2, allowing the middle parameter to vary. -/
theorem middle_pole_pair_primitive {p : V} {A B : V → ℝ} (a : AnalyticAt ℝ A p)
    (b : AnalyticAt ℝ B p) (closed : pd 2 A =ᶠ[𝓝 p] pd 0 B) :
    ∃ Z : V → ℝ,AnalyticAt ℝ Z p ∧ pd 0 Z =ᶠ[𝓝 p] A ∧ pd 2 Z =ᶠ[𝓝 p] B := by
  let S := nullMiddleSwap
  have inv (v : V) : S (S v)=v := (null_middle_swap_readings v).1
  have pull {f : V → ℝ} {y : V} (h : AnalyticAt ℝ f (S y)) (i j : Fin 3)
      (e : S (basisVector i)=basisVector j) : pd i (f ∘ S) y=pd j f (S y) := by
    unfold pd;rw [fderiv_comp y h.differentiableAt S.differentiableAt,S.fderiv,ContinuousLinearMap.comp_apply,e]
  have lim : Tendsto S (𝓝 (S p)) (𝓝 p) := by
    simpa only [inv] using (S.continuous.continuousAt (x:=S p)).tendsto
  have aa := (show AnalyticAt ℝ A (S (S p)) by rw [inv]; exact a).comp (S.analyticAt _)
  have ab := (show AnalyticAt ℝ B (S (S p)) by rw [inv]; exact b).comp (S.analyticAt _)
  obtain ⟨w,aw,dx,dz⟩ := analytic_pair_primitive aa ab (by
    filter_upwards [lim.eventually (closed.and (a.eventually_analyticAt.and b.eventually_analyticAt))] with y h
    rw [pull h.2.1 2 2 (null_middle_swap_readings p).2.2.2,
      pull h.2.2 1 0 (null_middle_swap_readings p).2.2.1,h.1])
  refine ⟨w ∘ S,aw.comp (S.analyticAt p),?_,?_⟩
  · filter_upwards [S.continuous.continuousAt.tendsto.eventually (dx.and aw.eventually_analyticAt)] with y h
    simpa [Function.comp_apply,inv] using (pull h.2 0 1 (null_middle_swap_readings p).2.1).trans h.1
  · filter_upwards [S.continuous.continuousAt.tendsto.eventually (dz.and aw.eventually_analyticAt)] with y h
    simpa [Function.comp_apply,inv] using (pull h.2 2 2 (null_middle_swap_readings p).2.2.2).trans h.1

/-- An analytic map with an invertible Cartesian Jacobian determines a
local homeomorphism with analytic inverse at its image mark, for either
orientation of the coordinates. -/
theorem null_analytic_coordinate_inverse {D : V → V} {p : V} (an : AnalyticAt ℝ D p)
    (det : (jac D p).det≠0) :
    ∃ K : PartialHomeomorph V V,(K : V → V)=D ∧ p∈K.source ∧ AnalyticAt ℝ K.symm (D p) := by
  have unit := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  let J := fderiv ℝ D p
  have eq : (jac D p).mulVec=J := funext (mat_action _ _)
  let A := (LinearEquiv.ofBijective J.toLinearMap ⟨eq ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
    eq ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt D (A : V →L[ℝ] V) p := an.hasStrictFDerivAt
  let K := strict.toPartialHomeomorph D
  have src : p∈K.source := strict.mem_toPartialHomeomorph_source
  refine ⟨K,rfl,src,?_⟩
  have hin := K.map_source src
  apply K.analyticAt_symm hin (i:=A)
  · simpa [K.left_inv src] using an
  · rw [K.left_inv src]; rfl

end
end Ericksen.OneTwist
