import Ericksen.DeterminedSegmentEquation
import Ericksen.AnalyticPathEquation
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory MvPolynomial
noncomputable section

/-- A differentiable solution of a finite determined polynomial system in
Cartesian coordinates is jointly real analytic near its mark. No commuting
off-solution vector fields, constant rank, or analytic solution map is assumed.
The proof inverts the integrated equation on continuous paths and evaluates
the recovered path at its endpoint. -/
theorem analytic_of_net_polynomial_law {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → κ → MvPolynomial κ ℝ} {S : (ι→ℝ) → κ→ℝ} {z : ι→ℝ}
    (law : ∀ᶠ y in 𝓝 z,netPolynomialLaw P S y) : AnalyticAt ℝ S z := by
  let W (h : ι→ℝ) (k : κ) := netMarkedPath (fun y=>S y k) z h
  have reg k : ∀ᶠ y in 𝓝 z,ContinuousAt (fun x=>S x k) y := law.mono fun _ hy=>(hy k).1.continuousAt
  have zero : W 0=0 := by
    funext k; apply ContinuousMap.ext; intro t
    simpa [W] using (net_marked_path_eq (reg k)).self_of_nhds t
  have lim : Tendsto W (𝓝 0) (𝓝 0) := tendsto_pi_nhds.mpr fun k=>net_marked_path_tendsto (reg k)
  have aw := analytic_parameter_sum (fun i v k=>netPrimitive (netPathPolynomial (P i k) (S z) v))
    (fun i=>net_path_polynomial_analytic (P i) _) W zero (by change Tendsto W _ (𝓝 (W 0)); rwa [zero]) (net_determined_path_eq law)
  apply analyticAt_pi_iff.mpr
  intro k
  let ev := ContinuousMap.evalCLM ℝ (1:unitInterval) (M:=ℝ)
  have ak : AnalyticAt ℝ (fun h=>W h k 1+S z k) 0 :=
    ((ev.analyticAt _).comp ((analyticAt_pi_iff.mp aw) k)).add analyticAt_const
  have shift : AnalyticAt ℝ (fun y : ι→ℝ=>y-z) z := analyticAt_id.sub analyticAt_const
  have here : AnalyticAt ℝ (fun h=>W h k 1+S z k) (z-z) := by rwa [sub_self]
  apply (here.comp (f:=fun y=>y-z) shift).congr
  have hlim : Tendsto (fun y : ι→ℝ=>y-z) (𝓝 z) (𝓝 0) := by simpa using shift.continuousAt.tendsto
  filter_upwards [hlim.eventually (net_marked_path_eq (reg k))] with y hy
  change netMarkedPath (fun a=>S a k) z (y-z) 1+S z k=S y k
  rw [hy 1]; simp [add_sub_cancel_left]
end
end Ericksen.OneTwist
