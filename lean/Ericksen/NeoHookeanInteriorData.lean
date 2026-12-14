import Ericksen.NeoHookeanLinearization
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The nonlinear jet residual is real analytic on its entire finite
dimensional input space, including singular matrices. -/
theorem analytic_mixed_residual (x : (Fin 3→V) × V × V) :
    AnalyticAt ℝ (fun z : (Fin 3→V) × V × V=>mixedResidual z.1 z.2.1 z.2.2) x := by
  have ent (i j : Fin 3) : AnalyticAt ℝ (fun z : (Fin 3→V) × V × V=>z.1 i j) x:=
    (ContinuousLinearMap.proj j : V→L[ℝ]ℝ).analyticAt _ |>.comp
      (((ContinuousLinearMap.proj i : (Fin 3→V)→L[ℝ]V).analyticAt _).comp ((ContinuousLinearMap.fst ℝ (Fin 3→V) (V×V)).analyticAt _))
  have lap (i : Fin 3) : AnalyticAt ℝ (fun z : (Fin 3→V) × V × V=>z.2.1 i) x:=
    ((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp
      (((ContinuousLinearMap.fst ℝ V V).analyticAt _).comp ((ContinuousLinearMap.snd ℝ (Fin 3→V) (V×V)).analyticAt _))
  have grad (i : Fin 3) : AnalyticAt ℝ (fun z : (Fin 3→V) × V × V=>z.2.2 i) x:=
    ((ContinuousLinearMap.proj i : V→L[ℝ]ℝ).analyticAt _).comp
      (((ContinuousLinearMap.snd ℝ V V).analyticAt _).comp ((ContinuousLinearMap.snd ℝ (Fin 3→V) (V×V)).analyticAt _))
  have cof (i j : Fin 3) : AnalyticAt ℝ (fun z : (Fin 3→V) × V × V=>Matrix.adjugate (Matrix.of z.1) j i) x:=by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_three,Matrix.of_apply] <;>
      first | exact ((ent _ _).mul (ent _ _)).sub ((ent _ _).mul (ent _ _))
            | exact ((ent _ _).neg.mul (ent _ _)).add ((ent _ _).mul (ent _ _))
            | exact (((ent _ _).mul (ent _ _)).neg).add ((ent _ _).mul (ent _ _))
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr;intro i
    exact (lap i).sub (Finset.univ.analyticAt_sum fun j _=>(cof i j).mul (grad j))
  · simp only [mixedResidual,Matrix.det_fin_three];fun_prop

/-- A single closed smaller ball supports simultaneous Hölder
oscillation estimates on the whole second derivative of the placement
and first derivative of the pressure, for every exponent in (0,1]. -/
theorem weighted_holder_ball {F : V→V} {P : V→ℝ} {x : V}
    (sf : ContDiffAt ℝ 3 F x) (sp : ContDiffAt ℝ 2 P x) :
    ∃ r C : ℝ,0<r ∧ 0≤C ∧ ∀ y∈Metric.closedBall x r,∀ z∈Metric.closedBall x r,∀ μ : ℝ,0<μ → μ≤1 →
      ‖fderiv ℝ (fderiv ℝ F) y-fderiv ℝ (fderiv ℝ F) z‖≤C*dist y z^μ ∧
      ‖fderiv ℝ P y-fderiv ℝ P z‖≤C*dist y z^μ := by
  obtain ⟨K,U,hu,lip⟩:=((sf.fderiv_right (m:=2) (by decide)).fderiv_right (m:=1) (by decide)).exists_lipschitzOnWith
  obtain ⟨J,W,hw,lij⟩:=(sp.fderiv_right (m:=1) (by decide)).exists_lipschitzOnWith
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem hu hw)
  let s:=min (r/2) (1/2)
  have ps : 0<s:=lt_min (by linarith) (by norm_num)
  refine ⟨s,max (K:ℝ) (J:ℝ),ps,(K.coe_nonneg.trans (le_max_left ..)),?_⟩
  intro y hy z hz μ hμ μ1
  have inU {v : V} (h : v∈Metric.closedBall x s) : v∈U ∩ W:=sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt ((min_le_left ..).trans_lt (by linarith))))
  have b : dist y z≤1:=by
    have h:=dist_triangle_right y z x
    linarith [Metric.mem_closedBall.mp hy,Metric.mem_closedBall.mp hz,show s≤1/2 from min_le_right ..]
  have distpow : dist y z≤dist y z^μ:=by
    by_cases eq : dist y z=0
    · simp [eq,Real.zero_rpow hμ.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dist_nonneg (Ne.symm eq)) b μ1
  exact ⟨(lip.dist_le_mul _ (inU hy).1 _ (inU hz).1).trans (mul_le_mul (le_max_left ..) distpow dist_nonneg (K.coe_nonneg.trans (le_max_left ..))),
    (lij.dist_le_mul _ (inU hy).2 _ (inU hz).2).trans (mul_le_mul (le_max_right ..) distpow dist_nonneg (J.coe_nonneg.trans (le_max_right ..)))⟩

/-- Physical input for the interior regularity step of B.18. The actual
pullback satisfies the nonlinear system, real ellipticity, proper ellipticity
with multiplicity, and the smaller-ball weighted Hölder bounds. -/
theorem physical_mixed_interior (c : Chart) (p : V→ℝ) (iso : isochoric c)
    (bal : pressureBalances (spatialB c) p (placed c c.base.coords)) :
    let F:=placed c;let P:=p ∘ F;let x:=c.base.coords
    (∀ᶠ y in 𝓝 x,ContDiffAt ℝ 3 F y ∧ ContDiffAt ℝ 2 P y ∧
      mixedResidual (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0) ∧
      (∀ ξ : V,ξ≠0 → 0<(mixedSymbol (dot ξ ξ) ((chartJac F y).adjugate.transpose.mulVec ξ)).det) ∧
      ∀ a b : V,b≠0 → (∀ k : ℝ,a≠k • b) →
        let A:=(chartJac F y).adjugate.transpose
        let L:=mixedSymbol (normPencil a b) (covectorPencil (A.mulVec a) (A.mulVec b))
        (L.det.roots.filter (fun z=>0<z.im)).card=3 ∧ (L.det.roots.filter (fun z=>z.im<0)).card=3) ∧
    ∃ r C : ℝ,0<r ∧ 0≤C ∧ ∀ y∈Metric.closedBall x r,∀ z∈Metric.closedBall x r,∀ μ : ℝ,0<μ → μ≤1 →
      ‖fderiv ℝ (fderiv ℝ F) y-fderiv ℝ (fderiv ℝ F) z‖≤C*dist y z^μ ∧ ‖fderiv ℝ P y-fderiv ℝ P z‖≤C*dist y z^μ := by
  intro F P x
  have eq:=reference_neo_hookean_pressure c p iso bal
  have sf : ContDiffAt ℝ 3 F x:=(c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  refine ⟨?_,weighted_holder_ball sf eq.self_of_nhds.1⟩
  filter_upwards [eq,sf.eventually (by decide)] with y h s
  exact ⟨s,h.1,Prod.ext (sub_eq_zero.mpr (funext h.2.2)) (sub_eq_zero.mpr h.2.1),
    fun _ n=>neo_hookean_symbol_positive h.2.1 n,fun _ _ n i=>neo_hookean_pencil_split h.2.1 n i⟩

end
end Ericksen.Variable
