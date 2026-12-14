import Ericksen.RotationSectionInverse
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local
noncomputable section

/-- A C¹ arc has exactly its physical rotation length under the measured
pullback. The path identity need hold only as a germ at interval times. -/
theorem rotation_arc_length_transfer (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V) {b : ℝ}
    (dif : Differentiable ℝ P) (pos : ∀ p,0<(P p).1)
    (met : ∀ p h,sectionEnergy (fderiv ℝ P p h)/(b^2*(P p).1^2)=killingSectionGram (s p) h h)
    (h f : ℝ → ℝ × ℝ) (reg : ContDiff ℝ 1 h) (agree : ∀ t∈Icc (0:ℝ) 1,P ∘ h =ᶠ[𝓝 t] f) :
    killingArcLength s h=rotationArcLength b f := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have eq:=agree t ht
  have pt : P (h t)=f t:=eq.self_of_nhds
  have vel : deriv f t=fderiv ℝ P (h t) (deriv h t):=by
    rw [←eq.deriv_eq]
    exact ((dif (h t)).hasFDerivAt.comp_hasDerivAt t (reg.differentiable le_rfl t).hasDerivAt).deriv
  dsimp only [killingPlaneSpeed]
  rw [←met,←vel,←pt,Real.sqrt_div (show 0≤sectionEnergy (deriv f t) by unfold sectionEnergy;positivity),
    Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_pos (pos _)]
  rfl

/-- With a local analytic inverse on the positive half-plane, every finite
rotation walk lifts with exactly the same cost, even if an arc leaves the
half-plane outside its unit parameter interval. -/
theorem rotation_walk_lift {P Q : ℝ × ℝ → ℝ × ℝ} (s : ℝ × ℝ → V) {b : ℝ}
    (dif : Differentiable ℝ P) (pos : ∀ p,0<(P p).1)
    (met : ∀ p h,sectionEnergy (fderiv ℝ P p h)/(b^2*(P p).1^2)=killingSectionGram (s p) h h)
    (left : ∀ p,Q (P p)=p) (inv : ∀ y : ℝ × ℝ,0<y.1 → P (Q y)=y ∧ AnalyticAt ℝ Q y)
    {x y : ℝ × ℝ} {L : ℝ} (walk : RotationWalk b x y L) : KillingWalk s (Q x) (Q y) L := by
  induction walk with
  | arc f reg inside =>
    obtain ⟨h,rh,eq⟩:=rotation_lift_arc inv f reg inside
    have len:=rotation_arc_length_transfer P s dif pos met h f rh eq
    have endpt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Q (f t)=h t:=by
      have pt : P (h t)=f t:=(eq t ht).self_of_nhds
      rw [←pt,left]
    rw [endpt 0 (left_mem_Icc.mpr zero_le_one),endpt 1 (right_mem_Icc.mpr zero_le_one),←len]
    exact KillingWalk.arc h rh
  | reverse _ ih => exact ih.reverse
  | append _ _ ih ik => exact ih.append ik

/-- Entire source paths project with their exact cost, including constant
pieces, reversal, and concatenation. -/
theorem rotation_walk_project (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V) {b : ℝ}
    (reg : ContDiff ℝ 1 P) (pos : ∀ p,0<(P p).1)
    (met : ∀ p h,sectionEnergy (fderiv ℝ P p h)/(b^2*(P p).1^2)=killingSectionGram (s p) h h)
    {x y : ℝ × ℝ} {L : ℝ} (walk : KillingWalk s x y L) : RotationWalk b (P x) (P y) L := by
  induction walk with
  | stationary x =>
    have h:=RotationWalk.arc (ω:=b) (fun _ : ℝ=>P x) contDiff_const (fun _ _=>pos x)
    simpa [rotationArcLength] using h
  | arc f rf =>
    have eq:=rotation_arc_length_transfer P s (reg.differentiable le_rfl) pos met f (P ∘ f) rf (fun _ _=>Filter.EventuallyEq.rfl)
    rw [eq];exact RotationWalk.arc _ (reg.comp rf) (fun t _=>pos (f t))
  | reverse _ ih => exact ih.reverse
  | append _ _ ih ik => exact ih.append ik
end
end Ericksen.OneTwist
