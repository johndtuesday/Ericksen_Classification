import Ericksen.Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local
open scoped ContDiff

abbrev UnitTime := Icc (0 : ℝ) 1
abbrev Arc (E : Type*) [TopologicalSpace E] := C(UnitTime, E)
def clampTime := projIcc (0 : ℝ) 1 zero_le_one

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def constantArc : E →L[ℝ] Arc E :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const UnitTime
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by
        rw [one_mul]; exact ((ContinuousMap.const UnitTime x).norm_le (norm_nonneg x)).2 (fun _ => le_rfl))

private def primitive (p : Arc E) : Arc E where
  toFun := fun t => ∫ s in (0 : ℝ)..t.1, p (clampTime s)
  continuous_toFun := by
    have ct := p.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
    exact (intervalIntegral.continuous_primitive (fun a b => ct.intervalIntegrable a b) 0).comp continuous_subtype_val

def volterra : Arc E →L[ℝ] Arc E :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := by
        intro f g; ext t
        change (∫ s in (0 : ℝ)..t.1, f (clampTime s) + g (clampTime s)) = _
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable ..)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable ..)
      map_smul' := by
        intro a f; ext t; apply intervalIntegral.integral_smul } 1 (fun f => by
          rw [one_mul]; apply ((primitive f).norm_le (norm_nonneg f)).2; intro t
          exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => f.norm_coe_le_norm (clampTime s))).trans
            (by simpa only [sub_zero,abs_of_nonneg t.2.1] using mul_le_of_le_one_right (norm_nonneg f) t.2.2))

theorem volterra_apply (f : Arc E) (t : UnitTime) :
    volterra f t = ∫ s in (0 : ℝ)..t.1, f (clampTime s) := rfl

structure AnalyticArcLift (f : E → F) where
  act : Arc E → Arc F
  analytic : AnalyticOnNhd ℝ act univ
  eval : ∀ p t, act p t = f (p t)

theorem analytic_integral_inverse [CompleteSpace E] (P : Fin 3 → E → E)
    (h : ∀ i y, AnalyticAt ℝ (P i) y) (c : E) :
    ∃ H : V × E → E, AnalyticAt ℝ H (0,c) ∧
      ∀ᶠ z : V × E in 𝓝 (0,c), H (z.1,z.2-∑ i, z.1 i • P i z.2) = z.2 := by
  let S (z : V × E) := ∑ i, z.1 i • (P i z.2 - P i c)
  let F (z : V × E) := z - (0,S z)
  let a : V × E := (0,c)
  have sc (i : Fin 3) : AnalyticAt ℝ (fun z : V × E => z.1 i) a :=
    ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt a.1).comp (f := Prod.fst) analyticAt_fst
  have anS : AnalyticAt ℝ S a := Finset.univ.analyticAt_sum (fun i _ =>
    (sc i).smul (((h i a.2).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const))
  have an : AnalyticAt ℝ F a := analyticAt_id.sub (analyticAt_const.prod anS)
  have zeroDD : fderiv ℝ S a = 0 := by
    dsimp only [S]
    rw [fderiv_sum (u := Finset.univ) (A := fun i (z : V × E) => z.1 i • (P i z.2-P i c)) (fun i _ => ((sc i).smul (((h i a.2).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const)).differentiableAt)]
    apply Finset.sum_eq_zero; intro i _
    rw [fderiv_smul (c := fun z : V × E => z.1 i) (f := fun z : V × E => P i z.2 - P i c) (sc i).differentiableAt (((h i a.2).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const).differentiableAt]
    apply ContinuousLinearMap.ext; intro v; simp [a,ContinuousLinearMap.smulRight_apply]
  let I := ContinuousLinearEquiv.refl ℝ (V × E)
  have hF : HasFDerivAt F (I : (V × E) →L[ℝ] (V × E)) a := by
    have hs := anS.differentiableAt.hasFDerivAt
    rw [zeroDD] at hs
    have z : (ContinuousLinearMap.prod (0 : (V × E) →L[ℝ] V) (0 : (V × E) →L[ℝ] E))=0 := rfl
    simpa [F,I,z] using (hasFDerivAt_id a).sub ((hasFDerivAt_const (0:V) a).prodMk hs)
  have strict : HasStrictFDerivAt F (I : (V × E) →L[ℝ] (V × E)) a := by
    rw [← hF.fderiv]; exact an.hasStrictFDerivAt
  let e := strict.toPartialHomeomorph F
  have ha : a∈e.source := strict.mem_toPartialHomeomorph_source
  have base : F a=a := by simp [F,S,a]
  have back : AnalyticAt ℝ e.symm a := base ▸ e.analyticAt_symm' ha an hF.fderiv
  let J (z : V × E) : V × E := (z.1,z.2+∑ i,z.1 i • P i c)
  have jbase : J a=a := by simp [J,a]
  have aj : AnalyticAt ℝ J a := analyticAt_fst.prod (analyticAt_snd.add (Finset.univ.analyticAt_sum
    fun i _ => (sc i).smul analyticAt_const))
  refine ⟨fun z => (e.symm (J z)).2,analyticAt_snd.comp ((jbase ▸ back).comp aj),?_⟩
  filter_upwards [e.open_source.mem_nhds ha] with z hz
  have eq : J (z.1,z.2-∑ i,z.1 i • P i z.2) = F z := by
    ext <;> simp [J,F,S,smul_sub,Finset.sum_sub_distrib]; abel
  rw [eq]; exact congrArg Prod.snd (e.left_inv hz)

end
end Ericksen.Frame
