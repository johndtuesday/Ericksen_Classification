import Ericksen.FlatPhysicalCover
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Frame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluate a continuous multilinear coefficient pointwise on continuous arcs. -/
def arcMultilinear {n : ℕ} (P : E [×n]→L[ℝ] F) : Arc E [×n]→L[ℝ] Arc F := by
  let val (v : Fin n → Arc E) : Arc F :=
    ⟨fun t=>P (fun j=>v j t),P.cont.comp (continuous_pi fun j=>(v j).continuous)⟩
  have upd (v : Fin n→Arc E) (j : Fin n) (a : Arc E) (t : UnitTime) :
      (fun i=>(Function.update v j a i) t)=Function.update (fun i=>v i t) j (a t) := by
    funext i;by_cases h : i=j
    · subst i;simp
    · simp only [Function.update_of_ne h]
  let B : MultilinearMap ℝ (fun _ : Fin n=>Arc E) (Arc F) := MultilinearMap.mk' val
    (by intro v i a b;ext t;change P _=P _+P _;simp only [upd,P.map_update_add,ContinuousMap.add_apply])
    (by intro v i c a;ext t;change P _=c • P _;simp only [upd,P.map_update_smul,ContinuousMap.smul_apply])
  apply B.mkContinuous ‖P‖
  intro v;apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>(v i).norm_coe_le_norm t)) (norm_nonneg _))

/-- Passing to paths cannot increase the operator norm of a Taylor coefficient. -/
theorem arc_multilinear_norm {n : ℕ} (P : E [×n]→L[ℝ] F) : ‖arcMultilinear P‖≤‖P‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v;apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>(v i).norm_coe_le_norm t)) (norm_nonneg _))

/-- For a continuous field analytic at x, substitution into paths is analytic
at the constant path x. The power-series radius is bounded from below by
the original radius, independently of the point of the path. -/
theorem analytic_substitution_constant [CompleteSpace F] (f : C(E,F)) (x : E)
    (an : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun u : Arc E=>f.comp u) (constantArc x) := by
  obtain ⟨p,r,hp⟩:=an
  let q : FormalMultilinearSeries ℝ (Arc E) (Arc F):=fun n=>arcMultilinear (p n)
  have radius : p.radius≤q.radius := FormalMultilinearSeries.radius_le_of_le fun n=>arc_multilinear_norm _
  refine ⟨q,r,hp.r_le.trans radius,hp.r_pos,?_⟩
  intro u hu
  have sum:=q.hasSum (EMetric.ball_subset_ball (hp.r_le.trans radius) hu)
  convert sum using 1
  ext t
  have hx : u t ∈ EMetric.ball (0:E) r := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right] at hu ⊢
    apply lt_of_le_of_lt _ hu
    exact
      ENNReal.ofReal_le_ofReal (u.norm_coe_le_norm t)
  have eval := (ContinuousMap.evalCLM ℝ t (M:=F)).hasSum sum
  exact (hp.hasSum hx).unique eval
end
end Ericksen.OneTwist
