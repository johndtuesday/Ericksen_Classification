import Ericksen.WeakMeridianTests

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- The two-dimensional virtual work density, including the four-dimensional radial Jacobian. -/
def meridianWork (A : P→Fin 2→Fin 2→ℝ) (ψ t : P→ℝ) (y : P) :=
  (y 0)^3*(∑ i,quotientFlux A ψ i y*fderiv ℝ t y (basisVector i))

/-- The derivatives of a test vanishing in a closed half-space vanish strictly inside it. -/
theorem cut_fderiv_zero {t : P→ℝ} {ε : ℝ} (cut : ∀ y : P,y 0≤ε → t y=0)
    {y : P} (h : y 0<ε) : fderiv ℝ t y=0 := by
  have eq : t =ᶠ[𝓝 y] fun _=>0 := by
    filter_upwards [(isOpen_lt (continuous_apply (0:Fin 2)) continuous_const).mem_nhds h] with q hq
    exact cut q hq.le
  simpa using eq.fderiv_eq (𝕜:=ℝ)

/-- A compact meridian work density is integrable for bounded Borel coefficients
and a C² phase on positive radius. No regularity on the axis is used. -/
theorem meridianWork_integrable {A : P→Fin 2→Fin 2→ℝ} {ψ t : P→ℝ} {H ε : ℝ}
    (meas : ∀ i j,Measurable (fun y=>A y i j)) (hH : 0≤H)
    (bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (ct : ContDiff ℝ 1 t) (hc : HasCompactSupport t)
    (ep : 0<ε) (cut : ∀ y : P,y 0≤ε → t y=0) : Integrable (meridianWork A ψ t) := by
  let U : Set P := {y | 0<y 0}
  have op : IsOpen U := isOpen_lt continuous_const (continuous_apply _)
  let w (i j : Fin 2) (y : P) := y 0^3*fderiv ℝ ψ y (basisVector j)*fderiv ℝ t y (basisVector i)
  have cw (i j) : Continuous (w i j) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : 0<y 0
    · exact (((continuous_apply (0:Fin 2)).continuousAt.pow 3).mul
        (((reg.continuousOn_fderiv_of_isOpen op (by norm_num)).clm_apply continuousOn_const).continuousAt
          (op.mem_nhds hy))).mul (((ct.continuous_fderiv le_rfl).clm_apply continuous_const).continuousAt)
    · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt (continuous_apply (0:Fin 2)) continuous_const).mem_nhds
        (lt_of_le_of_lt (not_lt.mp hy) ep)] with q hq
      simp [w,cut_fderiv_zero cut hq]
  have iw (i j) : Integrable (w i j) := by
    apply (cw i j).integrable_of_hasCompactSupport
    apply (hc.fderiv ℝ).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    apply Function.support_subset_iff'.mpr
    intro y hy
    simp [w,image_eq_zero_of_nmem_tsupport hy]
  let B (i j : Fin 2) : P→ℝ := U.indicator (fun y=>A y i j)
  have ib (i j) : Integrable (fun y=>B i j y*w i j y) := by
    apply (iw i j).bdd_mul ((meas i j).indicator op.measurableSet).aestronglyMeasurable
    refine ⟨H,fun y=>?_⟩
    by_cases h : y∈U
    · simpa [B,h,Real.norm_eq_abs] using bound y h i j
    · simpa [B,h] using hH
  apply (integrable_finset_sum Finset.univ fun i _=>integrable_finset_sum Finset.univ fun j _=>ib i j).congr
  filter_upwards with y
  by_cases h : y∈U
  · simp [meridianWork,quotientFlux,Fin.sum_univ_two,B,w,h]
    ring
  · have dz := cut_fderiv_zero cut (lt_of_le_of_lt (not_lt.mp h) ep)
    simp [meridianWork,B,w,h,dz]

/-- Testing on the plane with an integrable density supported at positive radius
is equivalent to its iterated positive-radius and axial integral. -/
theorem integral_positive_meridian {f : P→ℝ} (hf : Integrable f)
    (zero : ∀ y : P,y 0≤0 → f y=0) :
    (∫ y,f y) = ∫ r in Ioi (0:ℝ), ∫ z : ℝ,f ![r,z] := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have mp := (volume_preserving_finTwoArrow ℝ).symm e
  have hi : Integrable (f ∘ e.symm) (volume.prod volume) :=
    (mp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  calc
    (∫ y,f y) = ∫ p : ℝ×ℝ,f (e.symm p) ∂volume.prod volume := (mp.integral_comp e.symm.measurableEmbedding f).symm
    _ = ∫ r : ℝ, ∫ z : ℝ,f ![r,z] := integral_prod _ hi
    _ = _ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      apply integral_eq_zero_of_ae
      filter_upwards with z
      exact zero _ (not_lt.mp hr)

end
end Ericksen.Variable

