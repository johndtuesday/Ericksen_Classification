import Ericksen.CompactFieldCutoff
import Mathlib.Topology.ContinuousMap.Compact

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Asymptotics
open scoped ContDiff NNReal

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous family of linear maps acts pointwise on paths, continuously
in the two supremum norms. -/
def pathLinearAction : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let act (A : C(I,E →L[ℝ] F)) (u : C(I,E)) : C(I,F) :=
    ⟨fun i => A i (u i), A.continuous.clm_apply u.continuous⟩
  let B := LinearMap.mk₂ ℝ act
    (by intros; ext; rfl) (by intros; ext; rfl)
    (by intro A f g; ext i; exact (A i).map_add _ _) (by intro r A f; ext i; exact (A i).map_smul r _)
  refine LinearMap.mkContinuous₂ (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F)) (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) B 1 ?_
  intro A u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  exact ((A i).le_opNorm (u i)).trans (mul_le_mul (A.norm_coe_le_norm i) (u.norm_coe_le_norm i)
    (norm_nonneg (u i)) (norm_nonneg A))

/-- A Lipschitz derivative bounds the remainder of the first-order
approximation uniformly in the base point. -/
theorem field_taylor_remainder {f : E → F} (df : Differentiable ℝ f) {L : ℝ≥0}
    (lip : LipschitzWith L (fderiv ℝ f)) (x h : E) :
    ‖f (x+h)-f x-fderiv ℝ f x h‖ ≤ L * ‖h‖ * ‖h‖ := by
  have endmem : x+h ∈ closedBall x ‖h‖ := by simp [mem_closedBall,dist_eq_norm]
  simpa only [add_sub_cancel_left] using (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => df z) (fun z hz => by
      simpa only [← dist_eq_norm] using (lip.dist_le_mul z x).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) L.2))
    (mem_closedBall_self (norm_nonneg h)) endmem

/-- The derivative of pointwise substitution on a compact parameter space is
the pointwise action of the derivative of the field. -/
theorem path_substitution_derivative (f : E → F) (reg : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (u : C(I,E)) :
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,reg.continuous_fderiv (by simp)⟩
    HasFDerivAt (ContinuousMap.comp (⟨f,reg.continuous⟩ : C(E,F)))
      ((pathLinearAction (I := I) (E := E) (F := F)) (D.comp u)) u := by
  intro D
  have dreg := (contDiff_infty_iff_fderiv.mp reg).2
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (compact.fderiv ℝ) dreg (by simp)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have tend : Tendsto (fun v : C(I,E) => (L:ℝ) * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_norm).tendsto (0 : C(I,E))
  filter_upwards [tend (gt_mem_nhds hε)] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro i
  exact (field_taylor_remainder (reg.differentiable (by simp)) lip (u i) (v i)).trans
    (mul_le_mul ((mul_le_mul_of_nonneg_left (v.norm_coe_le_norm i) L.2).trans hv.le)
      (v.norm_coe_le_norm i) (norm_nonneg _) hε.le)

/-- Pointwise substitution of a smooth compactly supported field is smooth
to every finite order on the Banach space of continuous paths. -/
theorem path_substitution_smooth (n : ℕ) (f : E → F) (reg : ContDiff ℝ ∞ f) (compact : HasCompactSupport f) :
    ContDiff ℝ n (ContinuousMap.comp (⟨f,reg.continuous⟩ : C(E,F)) : C(I,E) → C(I,F)) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp _)
  | succ n ih =>
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,reg.continuous_fderiv (by simp)⟩
    have der := path_substitution_derivative (I := I) f reg compact
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (der u).differentiableAt,by simp,?_⟩
    have eq : fderiv ℝ (ContinuousMap.comp (⟨f,reg.continuous⟩ : C(E,F)) : C(I,E) → C(I,F)) =
        fun u => (pathLinearAction (I := I) (E := E) (F := F)) (D.comp u) := funext fun u => (der u).fderiv
    rw [eq]
    exact (pathLinearAction (I := I) (E := E) (F := F)).contDiff.comp (ih (fderiv ℝ f) (contDiff_infty_iff_fderiv.mp reg).2 (compact.fderiv ℝ))

end
end Ericksen.Plane
