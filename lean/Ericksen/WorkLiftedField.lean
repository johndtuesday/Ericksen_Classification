import Ericksen.WorkOrbitSpin
import Ericksen.InwardPolynomialFlow
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane.CylinderModes
open scoped ContDiff
noncomputable section

/-- The actual homogeneous matrix from (S4), matched to its work field. -/
def workLiftMatrix (γ : ℝ) (r : Fin 2) (u : Vec 6) : Mat :=
  if r=0 then ![![-γ,-u 2,-u 4],![u 0,0,0],![u 1,0,0]]
  else ![![0,u 2,0],![-u 0,-γ,-u 5],![0,u 3,0]]

/-- The nine-dimensional polynomial field for one step of the lifted flow. -/
def workLiftField (d : V) (γ : ℝ) (r : Fin 2) (p : Vec 6 × V) : Vec 6 × V :=
  (workOrbitField d r p.1,(workLiftMatrix γ r p.1).mulVec p.2)

/-- Evaluation of an analytic map on continuous paths at a constant path
gives analyticity of the original finite-dimensional map. -/
theorem analytic_of_arc_lift {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (lift : AnalyticArcLift f) (x : E) :
    AnalyticAt ℝ f x := by
  let ev:=ContinuousMap.evalCLM ℝ (0:UnitTime) (M:=G)
  have eq : f=fun y=>ev (lift.act (constantArc y)) := funext fun y=>(lift.eval (constantArc y) 0).symm
  rw [eq]
  exact (ev.analyticAt _).comp ((lift.analytic _ trivial).comp (constantArc.analyticAt x))

/-- The lifted field acts analytically on continuous paths. This proves
joint local analytic dependence in the flow construction for both choices. -/
theorem work_lift_arc (d : V) (γ : ℝ) (r : Fin 2) : Nonempty (AnalyticArcLift (workLiftField d γ r)) := by
  let E:=Vec 6 × V
  have u (i : Fin 6) : AnalyticArcLift (fun p : E=>p.1 i) :=
    .linear ((ContinuousLinearMap.proj i : Vec 6 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Vec 6) V))
  have v (i : Fin 3) : AnalyticArcLift (fun p : E=>p.2 i) :=
    .linear ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (Vec 6) V))
  have first : AnalyticArcLift (fun p : E=>workOrbitField d r p.1) := by
    apply AnalyticArcLift.pi; intro i;apply Classical.choice
    fin_cases r <;> fin_cases i <;> constructor <;> simp [workOrbitField,netFirstWorkField,netSecondWorkField,div_eq_mul_inv]
    all_goals repeat' first | exact u _ | exact AnalyticArcLift.const _ | apply AnalyticArcLift.add |
      apply AnalyticArcLift.sub | apply AnalyticArcLift.neg | apply AnalyticArcLift.mul
  have second : AnalyticArcLift (fun p : E=>(workLiftMatrix γ r p.1).mulVec p.2) := by
    apply AnalyticArcLift.pi; intro i;apply Classical.choice
    fin_cases r <;> fin_cases i <;> constructor <;> simp [workLiftMatrix,mulVec,dotProduct,Fin.sum_univ_three]
    all_goals repeat' first | exact u _ | exact v _ | exact AnalyticArcLift.const _ | apply AnalyticArcLift.add |
      apply AnalyticArcLift.sub | apply AnalyticArcLift.neg | apply AnalyticArcLift.mul
  exact ⟨first.pair second⟩

/-- The lifted polynomial fields are analytic everywhere, in particular at
states with vanishing work entries or zero speed. -/
theorem work_lift_field_analytic (d : V) (γ : ℝ) (r : Fin 2) (p : Vec 6 × V) :
    AnalyticAt ℝ (workLiftField d γ r) p := analytic_of_arc_lift (work_lift_arc d γ r).some p

/-- Smoothness of both components of the joint field on the full state space. -/
theorem work_lift_field_smooth (d : V) (γ : ℝ) (r : Fin 2) : ContDiff ℝ ∞ (workLiftField d γ r) :=
  contDiff_iff_contDiffAt.mpr fun p=>(work_lift_field_analytic d γ r p).contDiffAt
end
end Ericksen.OneTwist
