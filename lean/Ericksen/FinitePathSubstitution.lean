import Ericksen.PathSubstitution
namespace Ericksen.Repeated
open Set Metric Filter Topology Asymptotics Ericksen.Plane
open scoped ContDiff
noncomputable section

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On continuous paths into a proper space, C¹ substitution has the pointwise
Fréchet derivative. Uniform continuity on a closed ball suffices for the remainder. -/
theorem finite_path_derivative (f : E → F) (s : ContDiff ℝ 1 f) (u : C(I,E)) :
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,s.continuous_fderiv le_rfl⟩
    HasFDerivAt (ContinuousMap.comp (⟨f,s.continuous⟩ : C(E,F)))
      ((pathLinearAction (I:=I) (E:=E) (F:=F)) (D.comp u)) u := by
  intro D
  let K := closedBall (0:E) (‖u‖+1)
  have uc : UniformContinuousOn (fderiv ℝ f) K :=
    (isCompact_closedBall ..).uniformContinuousOn_of_continuous (s.continuous_fderiv le_rfl).continuousOn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,variation⟩:=Metric.uniformContinuousOn_iff_le.mp uc ε he
  filter_upwards [Metric.ball_mem_nhds (0:C(I,E)) (lt_min hδ (by norm_num : (0:ℝ)<1))] with v hv
  have small : ‖v‖ < min δ 1 := by simpa [Metric.mem_ball] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro i
  let a := u i
  have ha : a ∈ K := by simp only [K,mem_closedBall,dist_zero_right]; linarith [u.norm_coe_le_norm i]
  have dv := v.norm_coe_le_norm i
  have endmem : a+v i ∈ closedBall a ‖v‖ := by simpa [mem_closedBall,dist_eq_norm] using dv
  have diff := s.differentiable le_rfl
  have err := (convex_closedBall a ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _=>diff z) (φ:=fderiv ℝ f a) (C:=ε) (fun z hz=>by
      have h:=mem_closedBall.mp hz
      have hzK : z∈K := by
        change dist z 0 ≤ ‖u‖+1
        have k:=dist_triangle z a 0
        rw [dist_zero_right a] at k
        linarith [u.norm_coe_le_norm i,small.trans_le (min_le_right ..)]
      simpa only [dist_eq_norm] using variation z hzK a ha (h.trans (small.le.trans (min_le_left ..))))
    (mem_closedBall_self (norm_nonneg _)) endmem
  change ‖f (a+v i)-f a-fderiv ℝ f a (v i)‖ ≤ ε*‖v‖
  simp only [add_sub_cancel_left] at err
  exact err.trans (mul_le_mul_of_nonneg_left dv he.le)

/-- Substitution on the sup-norm path space preserves every finite order of
differentiability of the field, including the highest stated order. -/
theorem finite_path_substitution (k : ℕ) (f : E → F) (s : ContDiff ℝ k f) :
    ContDiff ℝ k (ContinuousMap.comp (⟨f,s.continuous⟩ : C(E,F)) : C(I,E) → C(I,F)) := by
  induction k generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp _)
  | succ k ih =>
    have s1 : ContDiff ℝ 1 f := s.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,s1.continuous_fderiv le_rfl⟩
    have der:=finite_path_derivative (I:=I) f s1
    apply (contDiff_succ_iff_fderiv (n := (k : WithTop ℕ∞))).mpr
    refine ⟨fun u=>(der u).differentiableAt,by simp,?_⟩
    have eq : fderiv ℝ (ContinuousMap.comp (⟨f,s.continuous⟩ : C(E,F)) : C(I,E) → C(I,F)) =
        fun u=>(pathLinearAction (I:=I) (E:=E) (F:=F)) (D.comp u) := funext fun u=>(der u).fderiv
    rw [eq]
    exact (pathLinearAction (I:=I) (E:=E) (F:=F)).contDiff.comp
      (ih (fderiv ℝ f) (s.fderiv_right (m:=k) (by simp)))

end
end Ericksen.Repeated
