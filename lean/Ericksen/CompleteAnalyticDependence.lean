import Ericksen.CompleteAnalyticTime
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Frame Ericksen.Plane.CylinderModes
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At any clock time the state map is analytic at the original initial
value. Analyticity transfers both forwards and backwards through the local
joint flow germ; connectedness then covers every real time. -/
theorem complete_flow_state_analytic {F : E → E} (lift : AnalyticArcLift F) (P : ℝ × E → E)
    (base : ∀ x,P (0,x)=x) (sol : ∀ x t,HasDerivAt (fun s=>P (s,x)) (F (P (t,x))) t)
    (x : E) (T : ℝ) : AnalyticAt ℝ (fun z=>P (T,z)) x := by
  let good:=fun t : ℝ=>AnalyticAt ℝ (fun z=>P (t,z)) x
  have reg : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun z=>(analytic_of_arc_lift lift z).contDiffAt
  have translate (t s : ℝ) (atStep : AnalyticAt ℝ P (s-t,P (t,x))) (h : good t) : good s := by
    have hs := atStep.comp (f:=fun z=>(s-t,P (t,z))) (analyticAt_const.prod h)
    apply hs.congr
    exact Eventually.of_forall fun z=>by simpa using (complete_time_add reg P base sol (s-t) t z).symm
  have near (t : ℝ) : ∀ᶠ s in 𝓝 t,good t ↔ good s := by
    have loc := (complete_flow_analytic_at_zero lift P base sol (P (t,x))).eventually_analyticAt
    have fwd : ContinuousAt (fun s : ℝ=>(s-t,P (t,x))) t := (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
    have back : ContinuousAt (fun s : ℝ=>(t-s,P (s,x))) t := (continuousAt_const.sub continuousAt_id).prodMk (sol x t).continuousAt
    have hf : Tendsto (fun s : ℝ=>(s-t,P (t,x))) (𝓝 t) (𝓝 (0,P (t,x))) := by simpa using fwd.tendsto
    have hb : Tendsto (fun s : ℝ=>(t-s,P (s,x))) (𝓝 t) (𝓝 (0,P (t,x))) := by simpa using back.tendsto
    filter_upwards [hf.eventually loc,hb.eventually loc] with s a b
    exact ⟨translate t s a,translate s t b⟩
  let S := {t | good t}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht=>(near t).mono fun _ h=>h.mp ht
  have cl : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht=>(near t).mono fun _ h hs=>ht (h.mpr hs))
  have init : (0:ℝ)∈S := by change AnalyticAt ℝ (fun z=>P (0,z)) x;simp only [base];exact analyticAt_id
  have full : S=univ := (IsClopen.eq_univ ⟨cl,op⟩ ⟨0,init⟩)
  exact (show T∈S from full.symm ▸ mem_univ T)

/-- Joint real analyticity of a complete flow in time and initial state at
every point of their product. Completeness is only assumed for individual
trajectories, and the field must admit an analytic lift to continuous arcs. -/
theorem complete_flow_joint_analytic {F : E → E} (lift : AnalyticArcLift F) (P : ℝ × E → E)
    (base : ∀ x,P (0,x)=x) (sol : ∀ x t,HasDerivAt (fun s=>P (s,x)) (F (P (t,x))) t)
    (p : ℝ × E) : AnalyticAt ℝ P p := by
  have state:=complete_flow_state_analytic lift P base sol p.2 p.1
  have zero:=complete_flow_analytic_at_zero lift P base sol (P p)
  have reg : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun z=>(analytic_of_arc_lift lift z).contDiffAt
  have param : AnalyticAt ℝ (fun q : ℝ × E=>(q.1-p.1,P (p.1,q.2))) p :=
    (analyticAt_fst.sub analyticAt_const).prod (state.comp analyticAt_snd)
  apply (zero.comp_of_eq param (by simp)).congr
  exact Eventually.of_forall fun q=>by simpa using (complete_time_add reg P base sol (q.1-p.1) p.1 q.2).symm
end
end Ericksen.OneTwist
