import Ericksen.ShellCurrentBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- The homogeneous rectangle law on a band, with its signed drift
factored out of the integral. -/
theorem shell_band_energy {f : ℝ → ℝ → ℝ} {ω C : ℝ} (h : shellCoverSolution f ω 0 C)
    (δ L : ℝ) (hd : 0<δ) (hw : δ≤Real.pi-δ) (hl : 0≤L) :
    (5*ω)*(∫ z in shellBand δ L,shellSquare f z)=shellBoundary (shellCurrents f ω) δ L := by
  have inside:=shell_band_subset δ L hd
  have eq:=shell_rectangle_energy f ω (δ,-L) (Real.pi-δ,L) ⟨hw,show -L≤L by linarith⟩
    (fun z hz=>(h z (inside hz)).1) (fun z hz=>(Real.sin_pos_of_pos_of_lt_pi (inside hz).1.1 (inside hz).1.2).ne')
    (fun z hz=>(h z (inside hz)).2.1)
  simpa only [shellBand,shellBoundary,shellSquare,mul_assoc,integral_const_mul] using eq

/-- Uniform square-integral bound on each member of the reciprocal-cut
exhaustion. The sign of the nonzero angular rate enters through |5ω|. -/
theorem shell_band_square_bound {f : ℝ → ℝ → ℝ} {ω C : ℝ} (h : shellCoverSolution f ω 0 C) (nw : ω≠0)
    (L : ℝ) (large : 1≤L) :
    (∫ z in shellBand (1/L) L,shellSquare f z)≤(2*Real.pi*((8+ω^2)*C^2)+4*C^2)/|5*ω| := by
  have lp : 0<L:=by linarith
  have hd : 0<1/L:=by positivity
  have d1 : 1/L≤1:=(div_le_one lp).mpr large
  have hw : 1/L≤Real.pi-1/L:=by linarith [Real.pi_gt_three]
  have eq:=shell_band_energy h _ _ hd hw lp.le
  have est:=shell_boundary_bound (shellCurrents f ω) (C^2) ((8+ω^2)*C^2) _ _ (sq_nonneg _) (by positivity)
    hd hw lp.le (shell_current_bounds h)
  rw [←eq,abs_mul] at est
  have pos:=abs_pos.mpr (mul_ne_zero (by norm_num : (5:ℝ)≠0) nw)
  apply (le_div_iff₀ pos).mpr
  have le:=mul_le_mul_of_nonneg_left (le_abs_self (∫ z in shellBand (1/L) L,shellSquare f z)) pos.le
  nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr (shell_cut_cost large))]

/-- The first whole-cover energy estimate in Appendix I.3.3. The C²
constant-source shell equation and the three printed uniform bounds suffice
for global square integrability of the actual longitude derivative in spherical area. -/
theorem shell_longitude_square_integrable {q : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution q ω K C) (nw : ω≠0) :
    IntegrableOn (shellSquare q) shellStrip := by
  let f:=fun s t=>q s t-K/6
  have data:=shell_cover_center h
  obtain ⟨sm,pos⟩:=shell_square_continuous data
  have finite:=shell_integrable_of_band_bound (shellSquare f) _ sm pos
    (fun n=>shell_band_square_bound data nw (n+1) (by simpa only [le_add_iff_nonneg_left] using (Nat.cast_nonneg n : (0:ℝ)≤n)))
  have eq : shellSquare f=shellSquare q:=by funext z;simp only [shellSquare,f,deriv_sub_const]
  rw [eq] at finite;exact finite
end
end Ericksen.Plane.Dilation
