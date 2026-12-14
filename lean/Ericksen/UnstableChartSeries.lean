import Ericksen.InwardFreeRayCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Finset
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The analytic unstable chart starts with a prescribed linear inclusion J. At each
higher degree the forcing is the field composed with the strict lower truncation. -/
def unstableSeries (A : E →L[ℝ] E) (J : D →L[ℝ] E) (g : FormalMultilinearSeries ℝ E E)
    (n : ℕ) : D [×n]→L[ℝ] E :=
  if n<2 then (J.fpowerSeries 0) n else
    (radialResolvent A n).compContinuousMultilinearMap
      (g.comp (fun i => if _hi : i<n then unstableSeries A J g i else 0) n)
termination_by n

/-- The prescribed constant and linear terms come directly from the series of J at zero. -/
theorem unstable_series_low (A : E →L[ℝ] E) (J : D →L[ℝ] E) (g : FormalMultilinearSeries ℝ E E)
    {n : ℕ} (hn : n<2) : unstableSeries A J g n=J.fpowerSeries 0 n := by
  rw [unstableSeries,if_pos hn]

/-- Positive integer orders above one use the actual bounded radial resolvent. -/
theorem unstable_series_high (A : E →L[ℝ] E) (J : D →L[ℝ] E) (g : FormalMultilinearSeries ℝ E E)
    {n : ℕ} (hn : 2≤n) : let p := unstableSeries A J g
    p n=(radialResolvent A n).compContinuousMultilinearMap (g.comp (chartTruncate p n) n) := by
  intro p
  change unstableSeries A J g n=_
  rw [unstableSeries,if_neg (by omega : ¬n<2)]
  rfl

/-- The unstable Taylor recursion converges on a ball of positive radius. The sole
denominator loss is controlled uniformly on every degree at least two. -/
theorem unstable_series_radius (A : E →L[ℝ] E) (J : D →L[ℝ] E) (g : FormalMultilinearSeries ℝ E E)
    (gr : 0<g.radius) : 0<FormalMultilinearSeries.radius (𝕜:=ℝ) (unstableSeries A J g) := by
  let p := unstableSeries A J g
  let C := ‖fastPart A‖+‖slowPart A‖+‖growingPart A‖
  have cp : 0≤C := by dsimp [C]; positivity
  have pz : p 0=0 := by rw [show p 0=J.fpowerSeries 0 0 from unstable_series_low A J g (by decide)]; ext; simp
  apply normal_recurrence_radius p g gr pz cp (le_refl (0:ℝ))
  intro n hn
  have nh : 2≤n := by omega
  have h := (radialResolvent A n).norm_compContinuousMultilinearMap_le (g.comp (chartTruncate p n) n)
  rw [←unstable_series_high A J g nh] at h
  simp only [zero_mul,add_zero]
  apply h.trans (mul_le_mul _ (nonlinear_comp_trunc_norm g p (by omega)) (norm_nonneg _) cp)
  have bound : (1:ℝ)≤(n:ℝ)-1 := by
    have bound₂ : (2:ℝ)≤n := by exact_mod_cast nh
    linarith
  exact (unstable_resolvent_decay A n nh).trans (mul_le_of_le_one_left cp (inv_le_one_of_one_le₀ bound))

/-- At positive order the full composition differs from its strict input truncation
by just the one-block term, the derivative of the field applied to the top input. -/
theorem unstable_comp_top {R : E → E} {g : FormalMultilinearSeries ℝ E E} (hg : HasFPowerSeriesAt R g 0)
    (p : FormalMultilinearSeries ℝ D E) {n : ℕ} (hn : 0<n) (v : D) :
    g.comp p n (fun _ => v)=fderiv ℝ R 0 (p n fun _ => v)+g.comp (chartTruncate p n) n (fun _ => v) := by
  classical
  let f := fun (c : Composition n) => (g.compAlongComposition p c) (fun _ => v)
  let t := fun (c : Composition n) => (g.compAlongComposition (chartTruncate p n) c) (fun _ => v)
  have each (c : Composition n) : f c=(if c=Composition.single n hn then fderiv ℝ R 0 (p n fun _ => v) else 0)+t c := by
    by_cases eq : c=Composition.single n hn
    · subst c
      let v₀ := fun j : ℕ => p j (fun _ => v)
      have z : t (Composition.single n hn)=0 := by
        change g _ ((chartTruncate p n).applyComposition _ (fun _ => v))=0
        apply (g _).map_coord_zero ⟨0,by simp⟩
        simp [FormalMultilinearSeries.applyComposition,chartTruncate,Composition.single_blocksFun]
        rfl
      rw [z,add_zero,if_pos rfl,hg.fderiv_eq,continuousMultilinearCurryFin1_apply]
      change g 1 (fun i => v₀ ((Composition.single n hn).blocksFun i))=_
      simp [Composition.single_blocksFun,Fin.snoc_zero,v₀]
    · rw [if_neg eq,zero_add]
      apply congrArg (g c.length)
      funext i
      simp [FormalMultilinearSeries.applyComposition,chartTruncate,(Composition.ne_single_iff hn).mp eq i]
  simp only [FormalMultilinearSeries.comp,ContinuousMultilinearMap.sum_apply]
  change ∑ c,f c=_+∑ c,t c
  rw [sum_congr rfl (fun c _ => each c),sum_add_distrib]
  simp

end
end Ericksen.Plane.CylinderModes
