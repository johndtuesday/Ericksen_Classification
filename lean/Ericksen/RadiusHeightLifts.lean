import Ericksen.PhysicalKillingRotation
namespace Ericksen.OneTwist
open Set Filter Topology
open scoped unitInterval ContDiff
noncomputable section

/-- Squared ordinary Euclidean length in the radius-height coordinates. -/
def sectionEnergy (u : ℝ × ℝ) := u.1^2+u.2^2

/-- Lower differential estimate measured in units of the target radius. -/
def radiusHeightLower (P : ℝ × ℝ → ℝ × ℝ) (c : ℝ) : Prop :=
  ∀ p h,c*(P p).1^2*sectionEnergy h≤sectionEnergy (fderiv ℝ P p h)

/-- Positive shares in the Killing Gram metric give the lower differential
estimate for the actual radius-height map with coefficient b²δ². -/
theorem radius_height_lower_of_metric (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → Ericksen.Local.V)
    {b δ : ℝ} (spin : b≠0) (hd : 0<δ) (pos : ∀ p,0<(P p).1) (share : ∀ p i,δ≤s p i)
    (sum : ∀ p,∑ i,s p i=1) (metric : ∀ p h,sectionEnergy (fderiv ℝ P p h)/(b^2*(P p).1^2)=
      killingSectionGram (s p) h h) : radiusHeightLower P (b^2*δ^2) := by
  intro p h
  have eq:=(div_eq_iff (mul_ne_zero (pow_ne_zero 2 spin) (pow_ne_zero 2 (pos p).ne'))).mp (metric p h)
  have lo:=(killing_section_bounds _ hd.le (share p) (sum p) h).1
  rw [eq];dsimp only [sectionEnergy]
  convert mul_le_mul_of_nonneg_right lo (show 0≤b^2*(P p).1^2 by positivity) using 1 <;> ring

/-- A positive radius-scaled lower derivative estimate gives an invertible
differential at every point and a local homeomorphism in ambient coordinates. -/
theorem radius_height_local_inverse (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) :
    (∀ p,Function.Bijective (fderiv ℝ P p)) ∧ IsLocalHomeomorph P := by
  have rank (p) : Function.Bijective (fderiv ℝ P p):=by
    have inj : Function.Injective (fderiv ℝ P p):=by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro u hu
      change fderiv ℝ P p u=0 at hu
      have h:=low p u
      rw [hu] at h
      have k : 0<c*(P p).1^2:=mul_pos hc (sq_pos_of_pos (pos p))
      have zero : sectionEnergy u≤0:=le_of_mul_le_mul_left (a:=c*(P p).1^2) (by simpa [sectionEnergy] using h) k
      dsimp [sectionEnergy] at zero
      apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    exact ⟨inj,LinearMap.surjective_of_injective (f:=(fderiv ℝ P p).toLinearMap) inj⟩
  exact ⟨rank,fun p=>by
    let e:=(LinearEquiv.ofBijective (fderiv ℝ P p).toLinearMap (rank p)).toContinuousLinearEquiv
    have h : HasStrictFDerivAt P (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p:=(an p).hasStrictFDerivAt
    exact ⟨h.toPartialHomeomorph P,h.mem_toPartialHomeomorph_source,rfl⟩⟩

/-- For any constant vector v, the target vector field (r,z) ↦ r v
has an everywhere smooth and uniformly bounded lift on the full source. -/
theorem radius_height_bounded_field (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) (v : ℝ × ℝ) :
    ∃ W : ℝ × ℝ → ℝ × ℝ,ContDiff ℝ ∞ W ∧ (∀ p,‖W p‖≤Real.sqrt (sectionEnergy v/c)) ∧
      ∀ p,fderiv ℝ P p (W p)=(P p).1 • v := by
  let W:=fun p=>Ring.inverse (fderiv ℝ P p) ((P p).1 • v)
  have rank:=(radius_height_local_inverse P an pos hc low).1
  have unit (p) : IsUnit (fderiv ℝ P p):=by
    let e:=(LinearEquiv.ofBijective (fderiv ℝ P p).toLinearMap (rank p)).toContinuousLinearEquiv
    exact ⟨⟨e,e.symm,ContinuousLinearMap.ext fun u=>e.apply_symm_apply u,ContinuousLinearMap.ext fun u=>e.symm_apply_apply u⟩,rfl⟩
  have inv (p) : AnalyticAt ℝ (fun q=>Ring.inverse (fderiv ℝ P q)) p:=by
    obtain ⟨u,hu⟩:=unit p
    have hi : AnalyticAt ℝ Ring.inverse (fderiv ℝ P p):=hu ▸ analyticAt_inverse (𝕜:=ℝ) (A:=(ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) u
    exact hi.comp (an p).fderiv
  have push p : fderiv ℝ P p (W p)=(P p).1 • v:=by
    dsimp only [W];rw [←ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (unit p),ContinuousLinearMap.one_apply]
  refine ⟨W,(contDiff_iff_contDiffAt.mpr fun p=>(inv p).contDiffAt).clm_apply
    ((contDiff_fst.comp (contDiff_iff_contDiffAt.mpr fun p=>(an p).contDiffAt)).smul contDiff_const),fun p=>?_,push⟩
  have h:=low p (W p);rw [push] at h
  have e : sectionEnergy ((P p).1 • v)=(P p).1^2*sectionEnergy v:=by simp [sectionEnergy,smul_eq_mul];ring
  rw [e] at h
  have bound : sectionEnergy (W p)*c≤sectionEnergy v:=by
    apply le_of_mul_le_mul_left (a:=(P p).1^2) _ (sq_pos_of_pos (pos p))
    nlinarith only [h]
  have hh : ‖W p‖^2≤sectionEnergy (W p):=by
    rw [Prod.norm_def];rcases le_total ‖(W p).1‖ ‖(W p).2‖ with h|h
    · rw [max_eq_right h,Real.norm_eq_abs,sq_abs];dsimp [sectionEnergy];nlinarith [sq_nonneg (W p).1]
    · rw [max_eq_left h,Real.norm_eq_abs,sq_abs];dsimp [sectionEnergy];nlinarith [sq_nonneg (W p).2]
  exact Real.le_sqrt_of_sq_le (hh.trans ((le_div_iff₀ hc).2 bound))
end
end Ericksen.OneTwist
