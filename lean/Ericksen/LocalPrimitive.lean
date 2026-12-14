import Ericksen.Statement
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Metric MeasureTheory

/-- Local Poincaré lemma for a Cartesian one-form. The derivative is symmetric
on an open ball through the marked point. The proof integrates along radii. -/
theorem pressure_of_closed_form (F : V → (V →L[ℝ] ℝ)) (o : V)
    (hyp : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ 1 F y ∧
      ∀ v w : V, fderiv ℝ F y v w = fderiv ℝ F y w v) :
    ∃ p : V → ℝ, ∀ᶠ y in 𝓝 o, HasFDerivAt p (F y) y := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hyp
  let K := closedBall o (R/2)
  have hK : K ⊆ ball o R := closedBall_subset_ball (by linarith)
  let path := fun (x : V) (t : ℝ) => o + t • (x-o)
  have path_in {x : V} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path x t ∈ K := by
    change dist (o + t • (x-o)) o ≤ R/2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      _ ≤ 1 * ‖x-o‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul, ← dist_eq_norm] using hx
  let G := fun x t => F (path x t) (x-o)
  let D := fun x t => F (path x t) + t • (fderiv ℝ F (path x t)) (x-o)
  have cpath : Continuous (fun z : V × ℝ => path z.1 z.2) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hGD (z : V × ℝ) (hz : z ∈ K ×ˢ Icc (0:ℝ) 1) :
      ContinuousAt (fun w : V × ℝ => G w.1 w.2) z ∧ ContinuousAt (fun w : V × ℝ => D w.1 w.2) z := by
    have hF := (hsub (hK (path_in hz.1 hz.2))).1
    have hf : ContinuousAt (fun w : V × ℝ => F (path w.1 w.2)) z := hF.continuousAt.comp (f := fun w : V × ℝ => path w.1 w.2) (cpath.continuousAt (x := z))
    have hdf : ContinuousAt (fun w : V × ℝ => fderiv ℝ F (path w.1 w.2)) z := ((hF.fderiv_right (m := 0) (by simp)).continuousAt).comp (f := fun w : V × ℝ => path w.1 w.2) (cpath.continuousAt (x := z))
    have hx := (continuous_fst.sub (continuous_const (y := o))).continuousAt (x := z)
    have e1 : ContinuousAt (fun w : V × ℝ => F (path w.1 w.2) (w.1-o)) z :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hf.prodMk hx)
    have e2 : ContinuousAt (fun w : V × ℝ => fderiv ℝ F (path w.1 w.2) (w.1-o)) z :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hdf.prodMk hx)
    exact ⟨e1, hf.add (continuous_snd.continuousAt.smul e2)⟩
  have cd : ContinuousOn (fun w : V × ℝ => D w.1 w.2) (K ×ˢ Icc (0:ℝ) 1) :=
    fun z hz => (hGD z hz).2.continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall o (R/2)).prod isCompact_Icc).exists_bound_of_continuousOn cd
  have line {x : V} (hx : x ∈ K) :
      ContinuousOn (G x) (Icc (0:ℝ) 1) ∧ ContinuousOn (D x) (Icc (0:ℝ) 1) := by
    have embed : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    exact ⟨fun t ht => ((hGD (x,t) ⟨hx,ht⟩).1.comp embed.continuousAt).continuousWithinAt,
      fun t ht => ((hGD (x,t) ⟨hx,ht⟩).2.comp embed.continuousAt).continuousWithinAt⟩
  have derivX {x : V} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      HasFDerivAt (fun x => G x t) (D x t) x := by
    obtain ⟨hf,sym⟩ := hsub (hK (path_in hx ht))
    have dh := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const o
    have seg := (dh.const_smul t).const_add o
    have H := ((hf.differentiableAt le_rfl).hasFDerivAt.comp x seg).clm_apply dh
    convert H using 1
    ext w
    simp [D, path, ContinuousLinearMap.comp_apply, add_comm]
    exact Or.inl (congrArg₂ (·-·) (sym x w) (sym o w))
  have derivT {x : V} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => t • F (path x t)) (D x t) t := by
    have hf := (hsub (hK (path_in hx ht))).1.differentiableAt le_rfl
    have seg := ((hasDerivAt_id t).smul_const (x-o)).const_add o
    simpa [D, path, add_comm] using (hasDerivAt_id t).smul (hf.hasFDerivAt.comp_hasDerivAt t seg)
  refine ⟨fun x => ∫ t in (0:ℝ)..1, G x t, ?_⟩
  filter_upwards [ball_mem_nhds o (show 0 < R/2 by linarith)] with x hx
  have hxK : x ∈ K := ball_subset_closedBall hx
  let ε := R/2 - dist x o
  have he : 0 < ε := sub_pos.mpr hx
  have incl : ball x ε ⊆ K := by
    intro z hz
    have hz' : dist z x < R/2-dist x o := hz
    exact le_of_lt (lt_of_le_of_lt (dist_triangle z x o) (by linarith))
  have uI : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have uO : uIoc (0:ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have intD : IntervalIntegrable (D x) volume 0 1 := ((line hxK).2.mono (by rw [uI])).intervalIntegrable
  have intG : IntervalIntegrable (G x) volume 0 1 := ((line hxK).1.mono (by rw [uI])).intervalIntegrable
  have Hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := G) (F' := D) (a := 0) (b := 1) (bound := fun _ => M) he
    (show ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (G z) (volume.restrict (uIoc 0 1)) from by
      filter_upwards [ball_mem_nhds x he] with z hz
      rw [uO]
      exact ((line (incl hz)).1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    intG (by rw [uO]; exact ((line hxK).2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ (fun t ht z hz => hM (z,t) ⟨incl hz, Ioc_subset_Icc_self (uO ▸ ht)⟩))
    intervalIntegrable_const
    (ae_of_all _ (fun t ht z hz => derivX (incl hz) (Ioc_subset_Icc_self (uO ▸ ht))))
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => derivT hxK (uI ▸ ht)) intD
  have answer : (∫ t in (0:ℝ)..1, D x t) = F x := by
    simpa [path] using v
  rwa [answer] at Hd

end
end Ericksen.Local
