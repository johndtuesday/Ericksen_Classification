import Ericksen.LinearVolterraTransport
import Ericksen.WholeArcAnalytic
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Frame Ericksen.Plane
noncomputable section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The transported path with specified initial vector. -/
def transportSolution (A : Arc (E →L[ℝ] E)) (e : E) : Arc E :=
  Ring.inverse (1-transportKernel A) (constantArc e)

/-- A path equals the canonical transported path exactly when it obeys the
Volterra integral equation with the specified initial data. -/
theorem transport_solution_iff (A : Arc (E →L[ℝ] E)) (e : E) (v : Arc E) :
    transportSolution A e=v ↔ v=constantArc e+transportKernel A v := by
  let K:=transportKernel A
  have unit:=transport_kernel_unit A
  constructor
  · rintro rfl
    have eq:=DFunLike.congr_fun (Ring.mul_inverse_cancel (1-K) unit) (constantArc e)
    change transportSolution A e-K (transportSolution A e)=constantArc e at eq
    exact sub_eq_iff_eq_add.mp eq
  · intro eq
    have h : (1-K) v=constantArc e := by change v-K v=_;rw [sub_eq_iff_eq_add];exact eq
    change Ring.inverse (1-K) (constantArc e)=v
    rw [← h,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ unit,ContinuousLinearMap.one_apply]

/-- The entire transported path depends real-analytically on the continuous
coefficient in the supremum norm, around every coefficient. -/
theorem transport_solution_analytic (A : Arc (E →L[ℝ] E)) (e : E) :
    AnalyticAt ℝ (fun B=>transportSolution B e) A := by
  let C : (Arc E →L[ℝ] Arc E) →L[ℝ] (Arc E →L[ℝ] Arc E):=(ContinuousLinearMap.compL ℝ (Arc E) (Arc E) (Arc E)) volterra
  let P:=pathLinearAction (I:=UnitTime) (E:=E) (F:=E)
  have kernel : AnalyticAt ℝ (transportKernel (E:=E)) A := by
    change AnalyticAt ℝ (fun B=>C (P B)) A
    exact ContinuousLinearMap.analyticAt (𝕜:=ℝ) (E:=Arc (E →L[ℝ] E)) (F:=Arc E →L[ℝ] Arc E) (C.comp P) A
  have h : AnalyticAt ℝ (fun B=>1-transportKernel B) A := analyticAt_const.sub kernel
  obtain ⟨u,hu⟩:=transport_kernel_unit A
  have inv : AnalyticAt ℝ Ring.inverse (1-transportKernel A) := hu ▸ analyticAt_inverse (𝕜:=ℝ) (A:=Arc E →L[ℝ] Arc E) u
  exact ((ContinuousLinearMap.apply ℝ (Arc E) (constantArc e)).analyticAt _).comp
    (inv.comp (f:=fun B=>1-transportKernel B) h)

/-- The position and velocity of the marked straight segment, as a
bounded linear function of the endpoint displacement. -/
def radialArgument : D →L[ℝ] Arc (D × D) :=
  LinearMap.mkContinuous {
    toFun:=fun z=>⟨fun t=>((t:ℝ) • z,z),(continuous_subtype_val.smul continuous_const).prodMk continuous_const⟩
    map_add':=by intro a b;ext t <;> simp [smul_add]
    map_smul':=by intro a b;apply ContinuousMap.ext;intro t;exact Prod.ext (smul_comm (t:ℝ) a b) rfl } 1 (by
      intro z;rw [one_mul];apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t;change max ‖(t:ℝ) • z‖ ‖z‖≤‖z‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact max_le (mul_le_of_le_one_left (norm_nonneg _) t.property.2) le_rfl)

/-- Global radial endpoint associated to an everywhere-defined continuous
linear system, with no flatness or integrability hypothesis. -/
def radialEndpoint (A : C(D × D,E →L[ℝ] E)) (e : E) (z : D) :=
  transportSolution (A.comp (radialArgument z)) e (1:UnitTime)

/-- Analytic dependence of the endpoint on the displacement at every point
of the vector space, including arbitrarily long displacement segments. -/
theorem radial_endpoint_analytic (A : C(D × D,E →L[ℝ] E)) (an : ∀ p,AnalyticAt ℝ A p)
    (e : E) (z : D) : AnalyticAt ℝ (radialEndpoint A e) z := by
  have coeff := (analytic_substitution_arc A an (radialArgument z)).comp (f:=radialArgument (D:=D))
    ((radialArgument (D:=D)).analyticAt z)
  exact ((ContinuousMap.evalCLM ℝ (1:UnitTime) (M:=E)).analyticAt _).comp
    ((transport_solution_analytic _ e).comp (f:=fun z=>A.comp (radialArgument z)) coeff)
end
end Ericksen.OneTwist
