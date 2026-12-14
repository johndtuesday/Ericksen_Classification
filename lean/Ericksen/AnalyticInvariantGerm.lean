import Ericksen.VariableNecessityReduction

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The two material readings of the physical strain are analytic wherever
the placement is analytic and the material point is inside the chart. -/
theorem analytic_material_invariants {c:Chart} {x:V} (hx:x∈c.source) (an:AnalyticAt ℝ (placed c) x) :
    AnalyticAt ℝ (fun q=>tracePair (spatialB c (placed c q))) x := by
  let J:=gradient c.place
  let B (y:V):=J y*(J y).transpose
  have col (j:Fin 3):AnalyticAt ℝ (fun y=>fderiv ℝ (placed c) y (basisVector j)) x:=
    ((ContinuousLinearMap.apply ℝ V (basisVector j)).analyticAt _).comp an.fderiv
  have entry (i j:Fin 3):AnalyticAt ℝ (fun y=>J y i j) x:=analyticAt_pi_iff.mp (col j) i
  have gram (i j:Fin 3):AnalyticAt ℝ (fun y=>B y i j) x:=Finset.univ.analyticAt_sum fun k _=>(entry i k).mul (entry j k)
  have trA : AnalyticAt ℝ (fun y=>(B y).trace) x:=Finset.univ.analyticAt_sum fun i _=>gram i i
  have minor (i j:Fin 3):AnalyticAt ℝ (fun y=>B y i i*B y j j-B y i j*B y j i) x:=((gram i i).mul (gram j j)).sub ((gram i j).mul (gram j i))
  have trB : AnalyticAt ℝ (fun y=>(B y).adjugate.trace) x:=by
    apply (((minor 0 1).add (minor 0 2)).add (minor 1 2)).congr
    filter_upwards [] with y;simp [Matrix.trace,Fin.sum_univ_three,adjugate_fin_three];ring
  have pair:AnalyticAt ℝ (fun y=>tracePair (B y)) x:=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i <;> first | exact trA | exact trB
  apply pair.congr
  filter_upwards [c.openSource.mem_nhds hx] with y hy
  have back:inverseCoord c (placed c y)=y:=congrArg Material.coords (c.leftInv y hy)
  change tracePair (J y*(J y).transpose)=tracePair (J (inverseCoord c (placed c y))*(J (inverseCoord c (placed c y))).transpose)
  rw [back]

/-- Nonconstancy anywhere on a connected open analytic material region
implies nonconstancy in every spatial neighborhood of the mark. This
recovers the paper's connected-ball formulation even at critical points. -/
theorem connected_invariants_vary_at_mark {c:Chart} {U:Set V} (conn:IsPreconnected U)
    (base:c.base.coords∈U) (sub:U⊆c.source) (an:AnalyticOnNhd ℝ (placed c) U) {a b:V}
    (ha:a∈U) (hb:b∈U) (diff:tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) :
    ∀ s:ℝ,0<s → ∃ y∈Metric.ball (placed c c.base.coords) s,∃ w∈Metric.ball (placed c c.base.coords) s,
      tracePair (spatialB c y)≠tracePair (spatialB c w) := by
  let o:=placed c c.base.coords
  let I:=fun x=>tracePair (spatialB c (placed c x))
  have ai:AnalyticOnNhd ℝ I U:=fun x hx=>analytic_material_invariants (sub hx) (an x hx)
  intro s ps;by_contra! flat
  have near:I =ᶠ[𝓝 c.base.coords] (fun _=>I c.base.coords):=by
    filter_upwards [(an _ base).continuousAt (Metric.ball_mem_nhds o ps)] with y hy
    exact flat _ hy _ (Metric.mem_ball_self ps)
  have eq:=ai.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) conn base near
  exact diff ((eq ha).trans (eq hb).symm)

/-- B.19 on a connected open analytic material region, when two physical
strain readings differ somewhere in that region. Only regular six-test
spectral extraction remains as a mathematical input in this analytic version. -/
theorem connected_analytic_variable_return {c:Chart} (inc:incompressible c) (extract:sixTestSpectralExtraction)
    {U:Set V} (op:IsOpen U) (conn:IsPreconnected U) (base:c.base.coords∈U) (sub:U⊆c.source)
    (an:AnalyticOnNhd ℝ (placed c) U) {a b:V} (ha:a∈U) (hb:b∈U)
    (diff:tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) :
    ∃ f:Family,regularVariableFamily f ∧ listedFamily c f := by
  have vary:=connected_invariants_vary_at_mark conn base sub an ha hb diff
  obtain ⟨N,on,atN,_,vol⟩:=inc.1
  obtain ⟨R,pr,B⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds base) (on.mem_nhds atN))
  obtain ⟨z,r,regular,back⟩:=select_regular_six_test_ball inc vary pr
  obtain ⟨y,hy,mem,patch⟩:=extract c z r regular
  exact variable_subpatch_based_classification pr (fun x hx=>sub (B hx).1) (fun x hx=>an x (B hx).1)
    (fun x hx=>vol x (B hx).2) (back y mem) patch
end
end Ericksen.Variable
