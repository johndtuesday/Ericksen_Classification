import Ericksen.AnalyticBinaryCoframe
import Ericksen.PhysicalPoleGerm
import Ericksen.SimilarityMeridianMark
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Polarizing equality of the two quadratic measurements recovers the
mixed measurement on an arbitrary pair of parameter displacements. -/
theorem net_polarize_leaf_metric {p q A B C : ℝ} (D : V→L[ℝ] V)
    (law : ∀ v : V,p*(v 0)^2+q*(v 1)^2=A*(D v 0)^2+2*B*D v 0*D v 1+C*(D v 1)^2) (u v : V) :
    p*u 0*v 0+q*u 1*v 1=A*D u 0*D v 0+B*(D u 0*D v 1+D u 1*D v 0)+C*D u 1*D v 1 := by
  have sum:=law (u+v)
  simp only [map_add,Pi.add_apply] at sum
  linear_combination (sum-law u-law v)/2

/-- A smooth chart with analytic first coordinate, passive third coordinate,
and a constant nonsingular binary target metric is analytic if its diagonal
source metric is analytic. The chart can have either metric signature. -/
theorem analytic_pole_coframe (K : Chart) {z : V} (mem : z∈K.source) (A B C : ℝ)
    (nd : A*C-B^2≠0) {p q : V→ℝ} (ap : AnalyticAt ℝ p z) (aq : AnalyticAt ℝ q z)
    (first : AnalyticAt ℝ (fun x=>placed K x 0) z) (last : AnalyticAt ℝ (fun x=>placed K x 2) z)
    (metric : ∀ᶠ x in 𝓝 z,∀ v : V,let t:=fderiv ℝ (placed K) x v
      p x*(v 0)^2+q x*(v 1)^2=A*(t 0)^2+2*B*t 0*t 1+C*(t 1)^2) :
    AnalyticAt ℝ (placed K) z := by
  let D:=fderiv ℝ (placed K)
  let α (v : V) (x : V) := D x v 0
  let β (v : V) (x : V) := D x v 1
  have sm : ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ (placed K) x := by
    filter_upwards [K.openSource.mem_nhds mem] with x hx
    exact K.smooth.contDiffAt (K.openSource.mem_nhds hx)
  have drow (v : V) (i : Fin 3) : ∀ᶠ x in 𝓝 z,fderiv ℝ (fun y=>placed K y i) x v=D x v i := by
    filter_upwards [sm] with x hx
    exact DFunLike.congr_fun (hasFDerivAt_pi'.mp (hx.differentiableAt (by decide)).hasFDerivAt i).fderiv v
  have aa (v : V) : AnalyticAt ℝ (α v) z := by
    apply (((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp first.fderiv).congr
    exact drow v 0
  have onto := LinearMap.surjective_of_injective (f:=(D z).toLinearMap) (placed_derivative_injective K mem)
  obtain ⟨u,hu⟩:=onto (![B,C,0] : V)
  change D z u=(![B,C,0] : V) at hu
  have nz : B*α u z+C*β u z≠0 := by
    change B*D z u 0+C*D z u 1≠0
    rw [hu]
    change B*B+C*C≠0
    intro h
    have b : B=0 := by nlinarith [sq_nonneg C,sq_nonneg B]
    have c : C=0 := by nlinarith [sq_nonneg C,sq_nonneg B]
    exact nd (by simp [b,c])
  let g (v w : V) (x : V) := p x*v 0*w 0+q x*v 1*w 1
  have ab (v : V) : AnalyticAt ℝ (β v) z := by
    apply analytic_binary_covector A B C α β g u aa (fun w=>((ap.mul analyticAt_const).mul analyticAt_const).add
      ((aq.mul analyticAt_const).mul analyticAt_const)) _ nz _ v
    · have h := ((sm.self_of_nhds.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=u))).continuousAt
      exact (continuous_apply 1).continuousAt.comp h
    · filter_upwards [metric] with x hx
      exact fun w=>net_polarize_leaf_metric (D x) hx u w
  have second : AnalyticAt ℝ (fun x=>placed K x 1) z := by
    apply analytic_coordinate_primitive (a:=fun j=>β (basisVector j)) (fun j=>ab _)
    filter_upwards [sm,eventually_all.mpr (fun i : Fin 3=>drow (basisVector i) 1)] with x hx read
    refine ⟨(contDiffAt_pi.mp hx 1).differentiableAt (by decide),?_⟩
    intro h
    conv_lhs => rw [←basis_sum h,map_sum]
    simp only [map_smul,smul_eq_mul,read,β]
  apply analyticAt_pi_iff.mpr
  intro i; fin_cases i
  exact first
  exact second
  exact last
end
end Ericksen.OneTwist
