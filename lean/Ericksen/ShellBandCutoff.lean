import Ericksen.CompactShellTesting

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- Smooth interior test on a compact band. Its first factor cuts off at
the two colatitudes, and its second factor cuts off at the two longitudes. -/
def shellCutoff (δ L s t : ℝ) := (1-Real.sin δ/Real.sin s)*(1-(t/L)^2)

/-- The sine of the polar cut is the minimum sine on its closed band. -/
theorem shell_cut_sin_le (δ s : ℝ) (hd : 0≤δ) (lo : δ≤s) (hi : s≤Real.pi-δ) :
    Real.sin δ≤Real.sin s := by
  by_cases h : s≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h lo
  · rw [←Real.sin_pi_sub s];exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- Smoothness, exact partials and cancellation on all four bounding
lines of the analytic test. Only regular latitudes are needed. -/
theorem shell_cutoff_jets (δ L s t : ℝ) (ns : Real.sin s≠0) :
    ContDiffAt ℝ 1 (Function.uncurry (shellCutoff δ L)) (s,t) ∧
    shellT (shellCutoff δ L) s t=Real.sin δ*Real.cos s/(Real.sin s)^2*(1-(t/L)^2) ∧
    shellP (shellCutoff δ L) s t=(1-Real.sin δ/Real.sin s)*(-2*t/L^2) := by
  have sr : ContDiffAt ℝ 1 (fun z : ℝ × ℝ=>Real.sin z.1) (s,t):=(Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have reg : ContDiffAt ℝ 1 (Function.uncurry (shellCutoff δ L)) (s,t):=
    (contDiffAt_const.sub (contDiffAt_const.div sr ns)).mul (contDiffAt_const.sub ((contDiffAt_snd.div_const L).pow 2))
  have dt:=(((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_const s (Real.sin δ)).div (Real.hasDerivAt_sin s) ns)).mul_const (1-(t/L)^2)).deriv
  have dp:=(((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).div_const L).pow 2)).const_mul (1-Real.sin δ/Real.sin s)).deriv
  refine ⟨reg,?_,?_⟩
  · change deriv _ _=_;rw [show deriv (fun x=>shellCutoff δ L x t) s=_ from dt];ring
  · change deriv _ _=_;rw [show deriv (shellCutoff δ L s) t=_ from dp];ring

/-- The cutoff vanishes on both latitude edges and on both longitude
edges, irrespective of the values of an energy current there. -/
theorem shell_cutoff_edges (δ L : ℝ) (ns : Real.sin δ≠0) (nl : L≠0) :
    (∀ t,shellCutoff δ L δ t=0 ∧ shellCutoff δ L (Real.pi-δ) t=0) ∧
    (∀ s,shellCutoff δ L s L=0 ∧ shellCutoff δ L s (-L)=0) := by
  simp [shellCutoff,Real.sin_pi_sub,ns,nl]

/-- Pointwise cutoff and derivative bounds throughout the truncated rectangle.
The bound for the colatitude derivative tracks the actual polar distance. -/
theorem shell_cutoff_bounds (δ L : ℝ) (hd : 0<δ) (hl : 0<L) (z : ℝ × ℝ) (hz : z∈shellBand δ L) :
    let S:=Real.sin z.1;let a:=Real.sin δ;let η:=shellCutoff δ L
    0≤η z.1 z.2 ∧ η z.1 z.2≤1 ∧ |shellT η z.1 z.2|≤a/S^2 ∧ |shellP η z.1 z.2|≤2/L := by
  intro S a η
  have mem:=shell_band_subset _ _ hd hz
  have hs : 0<S:=Real.sin_pos_of_pos_of_lt_pi mem.1.1 mem.1.2
  have ha : 0<a:=Real.sin_pos_of_pos_of_lt_pi hd (lt_of_le_of_lt hz.1.1 mem.1.2)
  have small : a≤S:=shell_cut_sin_le _ _ hd.le hz.1.1 hz.2.1
  have r0 : 0≤1-a/S:=sub_nonneg.mpr ((div_le_one hs).mpr small)
  have r1 : 1-a/S≤1:=by linarith [div_nonneg ha.le hs.le]
  have ang : |z.2/L|≤1:=by rw [abs_div,abs_of_pos hl];exact (div_le_one hl).mpr (abs_le.mpr ⟨hz.1.2,hz.2.2⟩)
  have c0 : 0≤1-(z.2/L)^2:=by nlinarith [sq_le_sq.mpr (show |z.2/L|≤|(1:ℝ)| by simpa using ang)]
  have c1 : 1-(z.2/L)^2≤1:=by linarith [sq_nonneg (z.2/L)]
  obtain ⟨_,t,p⟩:=shell_cutoff_jets δ L z.1 z.2 hs.ne'
  refine ⟨mul_nonneg r0 c0,(mul_le_mul r1 c1 c0 zero_le_one).trans_eq (one_mul _),?_,?_⟩
  · rw [show shellT η z.1 z.2=_ from t,abs_mul,abs_div,abs_mul,abs_of_pos ha,abs_of_pos (sq_pos_of_pos hs),abs_of_nonneg c0]
    exact (mul_le_of_le_one_right (by positivity) c1).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le (Real.abs_cos_le_one _)) (sq_nonneg _))
  · rw [show shellP η z.1 z.2=_ from p,abs_mul,abs_of_nonneg r0,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hl)]
    have zz:=abs_le.mpr ⟨hz.1.2,hz.2.2⟩
    calc (1-a/S)*(|(-2:ℝ)| * |z.2|/L^2) ≤ |(-2:ℝ)| * |z.2|/L^2 := mul_le_of_le_one_left (by positivity) r1
         _ ≤ 2*L/L^2 := div_le_div_of_nonneg_right (by norm_num;linarith) (sq_nonneg _)
         _ = 2/L := by field_simp;ring
end
end Ericksen.Plane.Dilation
