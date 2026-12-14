import Ericksen.CompactSurfaceOrbit

namespace Ericksen.Plane
noncomputable section
open Set

/-- Uniqueness of a linear variational equation on a single closed interval.
The operator bound is obtained on that interval from continuity. -/
theorem variational_interval_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (u v : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (cont : ContinuousOn A (Icc a b))
    (du : ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t)
    (dv : ∀ t ∈ Icc a b, HasDerivAt v (A t (v t)) t) (initial : u a = v a) :
    u b = v b := by
  obtain ⟨s,_,bound⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cont.norm
  let w := fun t => u t - v t
  have dw (t) (ht : t ∈ Icc a b) : HasDerivAt w (A t (w t)) t := by
    simpa [w] using (du t ht).sub (dv t ht)
  have est (t) (ht : t ∈ Ico a b) : ‖A t (w t)‖ ≤ ‖A s‖ * ‖w t‖ + 0 := by
    rw [add_zero]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound ⟨ht.1,ht.2.le⟩) (norm_nonneg _))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=‖A s‖) (ε:=0)
    (fun t ht => (dw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dw t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (by simp [w,initial]) est b ⟨hab,le_rfl⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [gronwallBound] using h : ‖w b‖ ≤ 0))

/-- With the convention [R,Z] = DZ R - DR Z = Z, the rescaled axial
field solves the radial variational equation, at the one time in question. -/
theorem radial_axial_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (γ : ℝ → E) (a t : ℝ) (hz : DifferentiableAt ℝ Z (γ t))
    (vel : HasDerivAt γ (R (γ t)) t)
    (bracket : fderiv ℝ Z (γ t) (R (γ t)) - fderiv ℝ R (γ t) (Z (γ t)) = Z (γ t)) :
    HasDerivAt (fun s => Real.exp (a-s) • Z (γ s))
      (fderiv ℝ R (γ t) (Real.exp (a-t) • Z (γ t))) t := by
  have scalar := ((hasDerivAt_id t).const_sub a).exp
  have vector := hz.hasFDerivAt.comp_hasDerivAt t vel
  convert scalar.smul vector using 1
  simp only [Function.comp_apply,id_eq,mul_neg_one,map_smul,neg_smul]
  rw [eq_add_of_sub_eq bracket,smul_add]
  abel

/-- Frame transport on a single forward interval. Only the actions of J
on the two initial frame vectors, local derivatives of the fields along
the path, and continuity of DR along the path are needed. -/
theorem radial_frame_on_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (γ : ℝ → E) (J : ℝ → E →L[ℝ] E) (a b : ℝ) (hab : a ≤ b)
    (cont : ContinuousOn (fun t => fderiv ℝ R (γ t)) (Icc a b))
    (reg : ∀ t ∈ Icc a b, DifferentiableAt ℝ R (γ t) ∧ DifferentiableAt ℝ Z (γ t))
    (vel : ∀ t ∈ Icc a b, HasDerivAt γ (R (γ t)) t)
    (bracket : ∀ t ∈ Icc a b, fderiv ℝ Z (γ t) (R (γ t)) - fderiv ℝ R (γ t) (Z (γ t)) = Z (γ t))
    (initial : ∀ v ∈ ({R (γ a), Z (γ a)} : Set E), J a v = v)
    (variation : ∀ t ∈ Icc a b, ∀ v ∈ ({R (γ a), Z (γ a)} : Set E),
      HasDerivAt (fun s => J s v) (fderiv ℝ R (γ t) (J t v)) t) :
    J b (R (γ a)) = R (γ b) ∧ J b (Z (γ a)) = Real.exp (a-b) • Z (γ b) := by
  constructor
  · apply variational_interval_unique _ _ _ a b hab cont
    · exact fun t ht => variation t ht _ (by simp)
    · exact fun t ht => (reg t ht).1.hasFDerivAt.comp_hasDerivAt t (vel t ht)
    · exact initial _ (by simp)
  · apply variational_interval_unique _ _ _ a b hab cont
    · exact fun t ht => variation t ht _ (by simp)
    · exact fun t ht => radial_axial_variation R Z γ a t (reg t ht).2 (vel t ht) (bracket t ht)
    · simpa using initial (Z (γ a)) (by simp)

/-- The forward radial-frame obligation of §H.7.4 in an arbitrary real
normed space, without a global derivative bound or compactness assumption. -/
theorem radial_frame_transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (γ : ℝ → E) (J : ℝ → E →L[ℝ] E)
    (hr : ContDiff ℝ 1 R) (hz : Differentiable ℝ Z)
    (vel : ∀ t, 0 ≤ t → HasDerivAt γ (R (γ t)) t)
    (bracket : ∀ t, 0 ≤ t → fderiv ℝ Z (γ t) (R (γ t)) - fderiv ℝ R (γ t) (Z (γ t)) = Z (γ t))
    (initial : J 0 = ContinuousLinearMap.id ℝ E)
    (variation : ∀ t, 0 ≤ t → ∀ v, HasDerivAt (fun s => J s v) (fderiv ℝ R (γ t) (J t v)) t) :
    ∀ t, 0 ≤ t → J t (R (γ 0)) = R (γ t) ∧ J t (Z (γ 0)) = Real.exp (-t) • Z (γ t) := by
  intro t ht
  have path : ContinuousOn γ (Icc 0 t) := fun s hs => (vel s hs.1).continuousAt.continuousWithinAt
  simpa using radial_frame_on_interval R Z γ J 0 t ht
    ((hr.continuous_fderiv (by norm_num)).comp_continuousOn path)
    (fun s _ => ⟨hr.differentiable (by norm_num) _,hz _⟩) (fun s hs => vel s hs.1)
    (fun s hs => bracket s hs.1) (fun v _ => by simp [initial])
    (fun s hs v _ => variation s hs.1 v)

end
end Ericksen.Plane
