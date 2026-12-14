import Ericksen.FlowIntegralPath
import Ericksen.PathSubstitution
import Ericksen.FlowSmoothPropagation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Frame
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local inversion of the rescaled integral equation. Subtracting P(c)
makes the derivative of the correction vanish at (0,c). -/
theorem smooth_path_resolvent (P : E → E) (reg : ContDiff ℝ 2 P) (c : E) :
    ∃ H : ℝ × E → E, ContDiffAt ℝ 2 H (0,c) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (0,c), H (z.1,z.2-z.1 • P z.2) = z.2 := by
  let a : ℝ × E := (0,c)
  let S (z : ℝ × E) := z.1 • (P z.2 - P c)
  let F (z : ℝ × E) := z - (0,S z)
  have q : ContDiff ℝ 2 (fun z : ℝ × E => P z.2 - P c) := (reg.comp contDiff_snd).sub contDiff_const
  have sreg : ContDiff ℝ 2 S := contDiff_fst.smul q
  have freg : ContDiff ℝ 2 F := contDiff_id.sub (contDiff_const.prodMk sreg)
  have ds : HasFDerivAt S (0 : (ℝ × E) →L[ℝ] E) a := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := a)).smul ((q.differentiable (by norm_num) a).hasFDerivAt)
    have zero : (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0:E) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [ContinuousLinearMap.smulRight_apply]
    simpa [S,a,zero] using h
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have dF : HasFDerivAt F (I : (ℝ × E) →L[ℝ] (ℝ × E)) a := by
    have z : (ContinuousLinearMap.prod (0 : (ℝ × E) →L[ℝ] ℝ) (0 : (ℝ × E) →L[ℝ] E)) = 0 := rfl
    simpa [F,I,z] using (hasFDerivAt_id a).sub ((hasFDerivAt_const (0:ℝ) a).prodMk ds)
  let sm := freg.contDiffAt (x := a)
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let e := sm.toPartialHomeomorph F dF one
  have ha : a ∈ e.source := sm.mem_toPartialHomeomorph_source dF one
  have base : F a = a := by simp [F,S,a]
  have back : ContDiffAt ℝ 2 e.symm a := base ▸ sm.to_localInverse dF one
  let J (z : ℝ × E) := (z.1,z.2 + z.1 • P c)
  have jb : J a = a := by simp [J,a]
  have jr : ContDiff ℝ 2 J := contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  refine ⟨fun z => (e.symm (J z)).2,contDiffAt_snd.comp a ((jb ▸ back).comp a jr.contDiffAt),?_⟩
  filter_upwards [e.open_source.mem_nhds ha] with z hz
  have eq : J (z.1,z.2-z.1 • P z.2) = F z := by
    apply Prod.ext
    · simp [J,F]
    · simp [J,F,S,smul_sub]; abel
  rw [eq]
  exact congrArg Prod.snd (e.left_inv hz)

variable {K : Set E} {V : E → E}

/-- The Banach-space inverse produces the actual cutoff trajectory near
(0,x), jointly in signed time and the ambient initial state. -/
theorem cutoff_flow_smooth_zero (W : CompactFieldCutoff K V) (x : E) :
    ContDiffAt ℝ 2 (cutoffFlow W) (0,x) := by
  let F : C(E,E) := ⟨W.field,W.smooth.continuous⟩
  let P (p : Arc E) := volterra (F.comp p)
  have sr : ContDiff ℝ 2 P := volterra.contDiff.comp
    (path_substitution_smooth 2 W.field W.smooth W.compact)
  let c : Arc E := constantArc x
  obtain ⟨H,hs,law⟩ := smooth_path_resolvent P sr c
  let param (z : ℝ × E) := (z.1,constantArc z.2)
  have par : ContDiff ℝ 2 param := contDiff_fst.prodMk ((constantArc : E →L[ℝ] Arc E).contDiff.comp contDiff_snd)
  let last : UnitTime := ⟨1,by simp⟩
  let eval : Arc E →L[ℝ] E := ContinuousMap.evalCLM ℝ last
  have ans : ContDiffAt ℝ 2 (fun z : ℝ × E => eval (H (param z))) (0,x) :=
    eval.contDiff.contDiffAt.comp (0,x) (hs.comp (f := param) (0,x) par.contDiffAt)
  apply ans.congr_of_eventuallyEq
  have tend : Tendsto (fun z : ℝ × E => (z.1,scaledCutoffPath W z)) (𝓝 (0,x)) (𝓝 (0,c)) := by
    simpa [c,scaled_cutoff_path_zero] using (continuous_fst.prodMk (scaledCutoffPath W).continuous).tendsto (0,x)
  filter_upwards [tend law] with z hz
  have eq : scaledCutoffPath W z - z.1 • P (scaledCutoffPath W z) = constantArc z.2 := by
    simpa only [P,F,add_sub_cancel_right] using congrArg (fun p => p-z.1 • P (scaledCutoffPath W z))
      (scaled_cutoff_path_integral W z.1 z.2)
  change H (z.1,scaledCutoffPath W z - z.1 • P (scaledCutoffPath W z)) = scaledCutoffPath W z at hz
  rw [eq] at hz
  change cutoffFlow W z = eval (H (z.1,constantArc z.2))
  rw [hz]
  change cutoffFlow W z = cutoffFlow W (z.1*1,z.2)
  simp

/-- Joint C² regularity at every time and every ambient starting point. -/
theorem cutoff_flow_smooth (W : CompactFieldCutoff K V) : ContDiff ℝ 2 (cutoffFlow W) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  exact cutoff_flow_smooth_of_zero W univ (fun _ _ _ => trivial) (fun y _ => cutoff_flow_smooth_zero W y) x trivial t

end
end Ericksen.Plane
