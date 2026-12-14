import Ericksen.TrappedRadialLift

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Passage from a positive-radius tail to forward log time preserves the value
of the field, also for the right derivative at log time zero. -/
theorem radial_clock_forward {z : ℝ → E} {R : E → E} (s : ℝ) {t : ℝ}
    (ode : HasDerivAt z ((Real.exp (s+t))⁻¹ • R (z (Real.exp (s+t)))) (Real.exp (s+t))) :
    HasDerivAt (fun u => z (Real.exp (s+u))) (R (z (Real.exp (s+t)))) t := by
  have dt := ((hasDerivAt_const t s).add (hasDerivAt_id t)).exp
  simpa [Function.comp_def, smul_smul,Real.exp_ne_zero] using ode.scomp t dt

/-- Passing a lifted log-time derivative back to radius on the open exterior interval. -/
theorem radial_clock_backward {u : ℝ → D} {V : D → D} (s : ℝ) {r : ℝ} (hr : Real.exp s<r)
    (ode : HasDerivWithinAt (fun t => u (Real.exp (s+t))) (V (u r)) (Ici 0) (Real.log r-s)) :
    HasDerivAt u (r⁻¹ • V (u r)) r := by
  have pos := (Real.exp_pos s).trans hr
  have ht : 0<Real.log r-s := sub_pos.mpr ((Real.lt_log_iff_exp_lt pos).mpr hr)
  have chain := (ode.hasDerivAt (Ici_mem_nhds ht)).scomp r ((Real.hasDerivAt_log pos.ne').sub_const s)
  apply chain.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds pos] with v hv
  simp [Function.comp_def,Real.exp_log hv]

/-- A given cutoff in log time works on the entire open tail in radius. -/
theorem lifted_clock_tail {F : D → E} {R : E → E} {V : D → D} {U : Set D} {W : Set E} {q : E → D}
    (all : ∀ y : ℝ → E, (∀ t∈Ici (0:ℝ), y t∈W) →
      (∀ t∈Ici (0:ℝ), HasDerivWithinAt y (R (y t)) (Ici 0) t) →
      ∀ t∈Ici (0:ℝ), q (y t)∈U ∧ F (q (y t))=y t ∧ HasDerivWithinAt (q ∘ y) (V (q (y t))) (Ici 0) t)
    {z : ℝ → E} {s : ℝ}
    (start : ∀ t≥s, z (Real.exp t)∈W ∧ HasDerivAt z ((Real.exp t)⁻¹ • R (z (Real.exp t))) (Real.exp t)) :
    ∀ r∈Ioi (Real.exp s),q (z r)∈U ∧ F (q (z r))=z r ∧ HasDerivAt (q ∘ z) (r⁻¹ • V (q (z r))) r := by
  let y := fun t => z (Real.exp (s+t))
  have atclock (t : ℝ) (ht : 0≤t) := start (s+t) (le_add_of_nonneg_right ht)
  have stay t (ht : t∈Ici (0:ℝ)) : y t∈W := (atclock t ht).1
  have der t (ht : t∈Ici (0:ℝ)) : HasDerivWithinAt y (R (y t)) (Ici 0) t :=
    (radial_clock_forward s (atclock t ht).2).hasDerivWithinAt
  have laws := all y stay der
  intro r hr
  have pos := (Real.exp_pos s).trans hr
  have ht : 0<Real.log r-s := sub_pos.mpr ((Real.lt_log_iff_exp_lt pos).mpr hr)
  have h := laws (Real.log r-s) ht.le
  have atR : y (Real.log r-s)=z r := by simp [y,Real.exp_log pos]
  rw [atR] at h
  exact ⟨h.1,h.2.1,radial_clock_backward s hr h.2.2⟩

/-- Recover a single coordinate reading and one cutoff along a ray that eventually
solves the radial equation and tends to the mark. -/
theorem trapped_exterior_tail {F : D → E} {R : E → E} {V : D → D}
    (lift : trappedRadialLift F R V) (U : Set D) (hu : U∈𝓝 0)
    {z : ℝ → E} (lim : Tendsto z atTop (𝓝 0))
    (ode : ∀ᶠ r in atTop,HasDerivAt z (r⁻¹ • R (z r)) r) :
    ∃ (q : E → D) (s : ℝ), (∀ᶠ u in 𝓝 0, q (F u)=u) ∧ ∀ r∈Ioi (Real.exp s),
      q (z r)∈U ∧ F (q (z r))=z r ∧ HasDerivAt (q ∘ z) (r⁻¹ • V (q (z r))) r := by
  obtain ⟨W,hw,q,_,_,left,all⟩ := lift U hu
  have near : ∀ᶠ r in atTop, z r∈W := lim hw
  obtain ⟨s,start⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually (near.and ode))
  exact ⟨q,s,left,lifted_clock_tail all start⟩
end
end Ericksen.Plane.CylinderModes
