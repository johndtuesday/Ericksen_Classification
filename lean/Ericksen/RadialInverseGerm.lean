import Ericksen.AnalyticStableRays
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity and the two local inverse identities used to pull a field back to coordinates. -/
structure RadialInverseGerm (Φ : D → E) (L : D ≃L[ℝ] E) (ψ : E → D) : Prop where
  origin : ψ 0=0
  smooth : ContDiffAt ℝ 2 ψ 0
  derivative : HasStrictFDerivAt ψ L.symm.toContinuousLinearMap 0
  left : ∀ᶠ u in 𝓝 0, ψ (Φ u)=u
  right : ∀ᶠ w in 𝓝 0, Φ (ψ w)=w

theorem radial_inverse_exists [CompleteSpace D] {Φ : D → E} (L : D ≃L[ℝ] E)
    (reg : ContDiffAt ℝ 2 Φ 0) (fix : Φ 0=0) (lin : HasFDerivAt Φ L.toContinuousLinearMap 0) :
    ∃ ψ, RadialInverseGerm Φ L ψ := by
  have hd := reg.hasStrictFDerivAt' lin (by norm_num)
  let ψ := hd.localInverse Φ L 0
  refine ⟨ψ,?_,?_,?_,hd.eventually_left_inverse,?_⟩
  · simpa only [← fix] using hd.localInverse_apply_image
  · have h := reg.to_localInverse lin (by norm_num : 1≤(2:WithTop ℕ∞))
    rw [fix] at h
    exact h
  · have h := hd.to_localInverse
    rw [fix] at h
    exact h
  · simpa only [fix] using hd.eventually_right_inverse

def pulledRadialField (Φ : D → E) (ψ : E → D) (R : E → E) (u : D) : D :=
  fderiv ℝ ψ (Φ u) (R (Φ u))

/-- At a stationary mark the derivative of the pulled field is the conjugate of the
linearization. The derivative of the moving inverse differential multiplies the zero field. -/
theorem pulledRadialField_linearization {Φ : D → E} {L : D ≃L[ℝ] E} {ψ : E → D} {R : E → E}
    {A : E →L[ℝ] E} (inv : RadialInverseGerm Φ L ψ) (fix : Φ 0=0) (stationary : R 0=0)
    (lin : HasStrictFDerivAt Φ L.toContinuousLinearMap 0) (field : HasStrictFDerivAt R A 0) :
    HasStrictFDerivAt (pulledRadialField Φ ψ R)
      (L.symm.toContinuousLinearMap.comp (A.comp L.toContinuousLinearMap)) 0 := by
  have fd : ContDiffAt ℝ 1 (fderiv ℝ ψ) 0 := inv.smooth.fderiv_right (by norm_num)
  have dq := fd.hasStrictFDerivAt le_rfl
  rw [← fix] at dq field
  have h := (dq.comp 0 lin).clm_apply (field.comp 0 lin)
  simpa only [pulledRadialField, Function.comp_apply, fix, stationary, inv.derivative.hasFDerivAt.fderiv,
    map_zero,add_zero] using h

variable {S G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Restricting the local inverse to the invariant slice gives the bundled normal velocity there. -/
theorem pulledRadialField_on_slice {Φ : S×G → E} {L : (S×G) ≃L[ℝ] E}
    {ψ : E → S×G} {F : S → E} {R : E → E} {V : S → S}
    (inv : RadialInverseGerm Φ L ψ) (mark : F 0=0) (reg : ∀ᶠ x in 𝓝 0,DifferentiableAt ℝ F x)
    (atSlice : ∀ x, Φ (x,0)=F x) (law : ∀ᶠ x in 𝓝 0, fderiv ℝ F x (V x)=R (F x)) :
    ∀ᶠ x in 𝓝 0, pulledRadialField Φ ψ R (x,0)=(V x,0) := by
  let i := (ContinuousLinearMap.id ℝ S).prod (0 : S →L[ℝ] G)
  have left : (ψ ∘ F) =ᶠ[𝓝 0] i := by
    filter_upwards [(i.continuous.tendsto' 0 0 (map_zero _)).eventually inv.left] with x hx
    simpa [Function.comp_apply,i,atSlice] using hx
  have cf : ContinuousAt F 0 := reg.self_of_nhds.continuousAt
  have cp := cf.tendsto
  rw [mark] at cp
  filter_upwards [reg,law,cp.eventually (inv.smooth.eventually (by decide)),left.fderiv (𝕜:=ℝ)] with x dx eq dψ dleft
  have dh := fderiv_comp x (dψ.differentiableAt (by norm_num)) dx
  rw [dh,i.fderiv] at dleft
  change fderiv ℝ ψ (Φ (x,0)) (R (Φ (x,0)))=_
  rw [atSlice,← eq]
  exact DFunLike.congr_fun dleft (V x)

end
end Ericksen.Plane.CylinderModes
