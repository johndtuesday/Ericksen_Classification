import Ericksen.StableRadialQuadratic
import Mathlib.Analysis.Analytic.Uniqueness

namespace Ericksen.Plane.CylinderModes
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E
local notation "Bil" => E →L[ℝ] E →L[ℝ] E

theorem fastPart_commutes (A : EndR) (split : radialSplit A) (u : E) :
    fastPart A (A u)=(-2:ℝ) • fastPart A u := by
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split u
  have hz' : A z=(1:ℝ) • z := by simpa
  rw [(radial_parts_on_split A hx hy hz).1]
  norm_num [fastPart,map_add,hx,hy,hz,radialFilter_eigen _ _ _ _ _ hx,
    radialFilter_eigen _ _ _ _ _ hy,radialFilter_eigen _ _ _ _ _ hz']

theorem resonant_range_iff (A : EndR) (split : radialSplit A) (u : E) :
    (∃ v,(-2:ℝ) • v-A v=u) ↔ fastPart A u=0 := by
  constructor
  · rintro ⟨v,rfl⟩; rw [map_sub,map_smul,fastPart_commutes A split]; abel
  · intro h; exact ⟨_,by simpa [h] using radial_resolvent_fast A split u⟩

/-- Every quadratic change tangent to inclusion has the same slow-square resonant output
whenever its coefficients satisfy the homological equation. -/
theorem resonant_forcing_unique (A : EndR) (split : radialSplit A) {u v q : E}
    (fast : A q=(-2:ℝ) • q) (balance : q+(-2:ℝ) • v=A v+u) :
    q=fastPart A u := by
  have proj : fastPart A q=q := by norm_num [fastPart,radialFilter_eigen _ _ _ _ _ fast]
  have h := congrArg (fastPart A) balance
  simp only [map_add,map_smul,fastPart_commutes A split,proj] at h
  simpa [add_comm] using h

theorem quadratic_diagonal_unique {H K : Bil} (h : jetOrder (fun u => H u u-K u u) 3) (u : E) :
    H u u=K u u := by
  let q : E [×2]→L[ℝ] E := ((continuousMultilinearCurryFin1 ℝ E E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (H-K)).uncurryLeft
  have eq (v : E) : q (fun _ => v)=H v v-K v v := rfl
  have bound : Asymptotics.IsBigO (nhds 0) (fun v => q (fun _ => v)) (fun v : E => ‖v‖^(2+1)) := by
    simpa only [eq] using h
  exact sub_eq_zero.mp ((eq u).symm.trans (bound.continuousMultilinearMap_apply_eq_zero u))

theorem analytic_quadratic_diagonal_unique (R : E → E) (A : EndR) {H K : Bil}
    (h : jetOrder (fun u => R u-(A u+H u u)) 3) (k : jetOrder (fun u => R u-(A u+K u u)) 3) (u : E) :
    H u u=K u u := by
  apply quadratic_diagonal_unique (u:=u)
  apply (k.sub h).congr_left
  intro v; abel

/-- A uniform spectral bound for both branches, with the distance to the three weights visible. -/
theorem radial_resolvent_norm (A : EndR) {k b : ℝ} (hb : 0<b) (hf : b≤|k+2|)
    (hs : b≤|k+1|) (hg : b≤|k-1|) :
    ‖radialResolvent A k‖≤ b⁻¹*(‖fastPart A‖+‖slowPart A‖+‖growingPart A‖) := by
  have inv (u : ℝ) (h : b≤|u|) : ‖u⁻¹‖≤b⁻¹ := by
    simpa [Real.norm_eq_abs] using inv_anti₀ hb h
  unfold radialResolvent
  calc
    _ ≤ ‖(k+2)⁻¹ • fastPart A+(k+1)⁻¹ • slowPart A‖ + ‖(k-1)⁻¹ • growingPart A‖ := norm_add_le _ _
    _ ≤ (‖(k+2)⁻¹ • fastPart A‖+‖(k+1)⁻¹ • slowPart A‖)+‖(k-1)⁻¹ • growingPart A‖ := by gcongr; exact norm_add_le _ _
    _ ≤ b⁻¹*‖fastPart A‖+b⁻¹*‖slowPart A‖+b⁻¹*‖growingPart A‖ := by
      have piece (w : ℝ) (T : EndR) (h : b≤|w|) : ‖w⁻¹ • T‖≤b⁻¹*‖T‖ :=
        (ContinuousLinearMap.opNorm_smul_le w⁻¹ T).trans (mul_le_mul_of_nonneg_right (inv w h) (norm_nonneg _))
      exact add_le_add (add_le_add (piece _ _ hf) (piece _ _ hs)) (piece _ _ hg)
    _ = _ := by ring

theorem stable_resolvent_decay (A : EndR) (m n : ℕ) (degree : 3≤m+n) :
    ‖radialResolvent A (-(m:ℝ)-2*n)‖≤((m:ℝ)+n-2)⁻¹*(‖fastPart A‖+‖slowPart A‖+‖growingPart A‖) := by
  have bound : 3≤(m:ℝ)+n := by exact_mod_cast degree
  have nonneg := Nat.cast_nonneg (α:=ℝ) n
  apply radial_resolvent_norm A (by linarith) <;> rw [abs_of_nonpos (by linarith)] <;> linarith

theorem unstable_resolvent_decay (A : EndR) (n : ℕ) (degree : 2≤n) :
    ‖radialResolvent A (n:ℝ)‖≤((n:ℝ)-1)⁻¹*(‖fastPart A‖+‖slowPart A‖+‖growingPart A‖) := by
  have bound : 2≤(n:ℝ) := by exact_mod_cast degree
  apply radial_resolvent_norm A (by linarith) <;> rw [abs_of_nonneg (by linarith)] <;> linarith
end
end Ericksen.Plane.CylinderModes
