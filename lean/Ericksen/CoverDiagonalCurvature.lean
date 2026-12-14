import Ericksen.PhysicalCoverPullback
import Ericksen.DevelopedMetricCurvature
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Global linear change from principal parameters to (s,t,ℓ). Its
three coordinate columns are the actual material component directions. -/
def coverPrincipalChart : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y=>![y 0-y 2,y 1-y 2,y 2]
    map_add' := by intro a b;ext i;fin_cases i <;> simp <;> ring
    map_smul' := by intro c a;ext i;fin_cases i <;> simp <;> ring }

/-- The fixed linear chart is inverse to the three material clock
readings in both directions. -/
theorem cover_principal_inverse (y : V) :
    (fun i=>principalCoverRead i (coverPrincipalChart y))=y ∧
      coverPrincipalChart (fun i=>principalCoverRead i y)=y := by
  constructor <;> ext i <;> fin_cases i <;> simp +decide [coverPrincipalChart,principalCoverRead]

/-- The ith coordinate column in the diagonal chart is Zᵢ. -/
theorem cover_principal_column (i : Fin 3) :
    coverPrincipalChart (basisVector i)=principalCoverAxis i := by
  ext j;fin_cases i <;> fin_cases j <;> simp +decide [coverPrincipalChart,principalCoverAxis,basisVector]

/-- Diagonal metric entry in global principal parameters. -/
def coverMetricEntry (S : ℝ × ℝ → Vec 6 × V) (γ : ℝ) (w : V) (i j : Fin 3) (y : V) :=
  if i=j then w i*(principalCoverSpeed S γ i (coverPrincipalChart y))^2 else 0

/-- The diagonal entry is the actual pullback of the cover ruler by
the fixed linear change of coordinates. -/
theorem cover_metric_entry_pullback (S : ℝ × ℝ → Vec 6 × V) (γ : ℝ) (w : V) (i j : Fin 3) (y : V) :
    principalCoverMetric S γ w (coverPrincipalChart y) (coverPrincipalChart (basisVector i))
      (coverPrincipalChart (basisVector j))=coverMetricEntry S γ w i j y := by
  simp only [cover_principal_column,principalCoverMetric,principal_cover_duality,mul_ite,mul_one,mul_zero]
  by_cases h : i=j <;> simp [coverMetricEntry,h,Ne.symm]

/-- All four-index curvature readings in the global diagonal chart,
with the manuscript's positive rulers evaluated on the whole cover. -/
def coverCurvatureRow (S : ℝ × ℝ → Vec 6 × V) (γ : ℝ) (w : V) (i j k l : Fin 3) (y : V) :=
  leafCurvature (fun a b=>leafJet (coverMetricEntry S γ w a b) y) (fun a=>coverMetricEntry S γ w a a y) i j k l

/-- If an analytic diagonal metric agrees locally with a smooth Cartesian
development, all its analytic curvature rows vanish globally. Regularity
and nondegeneracy of the diagonal entries are required on the whole chart. -/
theorem analytic_diagonal_curvature_zero (g : Fin 3 → Fin 3 → V → ℝ) (D : V → V)
    (an : ∀ i j y,AnalyticAt ℝ (g i j) y) (nz : ∀ i y,g i i y≠0)
    (diag : ∀ i j y,i≠j → g i j y=0)
    (germ : ∀ᶠ y in 𝓝 0,ContDiffAt ℝ ∞ D y ∧ ∀ i j,metricEntry D i j y=g i j y)
    (i j k l : Fin 3) (y : V) :
    leafCurvature (fun a b=>leafJet (g a b) y) (fun a=>g a a y) i j k l=0 := by
  let R:=fun x=>leafCurvature (fun a b=>leafJet (g a b) x) (fun a=>g a a x) i j k l
  have analyticPD {h : V → ℝ} {z : V} (ah : AnalyticAt ℝ h z) (a : Fin 3) : AnalyticAt ℝ (pd a h) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVector a)).analyticAt _).comp ah.fderiv
  have analyticR : AnalyticOnNhd ℝ R univ := by
    intro z _
    let J:=fun x a b=>leafJet (g a b) x
    have first (a b c) : AnalyticAt ℝ (fun x=>leafFirstKind (J x) a b c) z :=
      ((analyticPD (an b c z) a).add (analyticPD (an a c z) b)).sub (analyticPD (an a b z) c)
    have rate (d a b c) : AnalyticAt ℝ (fun x=>leafFirstRate (J x) d a b c) z :=
      ((analyticPD (analyticPD (an b c z) a) d).add (analyticPD (analyticPD (an a c z) b) d)).sub (analyticPD (analyticPD (an a b z) c) d)
    exact (analyticAt_const.mul ((rate j i k l).sub (rate i j k l))).sub (Finset.univ.analyticAt_sum fun m _=>
      (((first i k m).mul (first j l m)).sub ((first j k m).mul (first i l m))).div (an m m z) (nz m z))
  have localR : R =ᶠ[𝓝 0] (fun _=>0) := by
    filter_upwards [eventually_eventually_nhds.mpr germ] with x h
    have gramD : gram (fun i=>pd i D x) (fun i=>g i i x) := by
      intro a b
      change metricEntry D a b x=_
      rw [h.self_of_nhds.2 a b]
      by_cases e : a=b <;> simp [e,diag]
    have eq := developed_metric_curvature_rows (h.mono fun _ v=>v.1) gramD (fun a=>nz a x) i j k l
    have jets : (fun a b=>leafJet (metricEntry D a b) x)=(fun a b=>leafJet (g a b) x) :=
      funext fun a=>funext fun b=>leaf_jet_congr (h.mono fun _ v=>v.2 a b)
    rwa [jets] at eq
  exact congrFun (analyticR.eq_of_eventuallyEq (fun _ _=>analyticAt_const) localR) y
end
end Ericksen.OneTwist
