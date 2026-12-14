import Ericksen.PhysicalShellEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- Interior colatitudes and unwrapped real longitude, with the ordinary
product Lebesgue measure. Spherical area is included in the integrands. -/
def shellStrip : Set (ℝ × ℝ) := Ioo 0 Real.pi ×ˢ univ

/-- A C² solution on the entire open angular cover with the three
uniform bounds of Appendix I.3.3. The longitude bound degenerates at both poles. -/
def shellCoverSolution (q : ℝ → ℝ → ℝ) (ω K C : ℝ) : Prop :=
  ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry q) z ∧ shellOperator ω q z.1 z.2=K ∧
    |q z.1 z.2|≤C ∧ |deriv (fun s=>q s z.2) z.1|≤C ∧ |deriv (q z.1) z.2|≤C*Real.sin z.1

/-- The three angular bounds also bound the centered homogeneous solution,
using a single constant independent of the two angular labels. -/
theorem shell_cover_center {q : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution q ω K C) :
    shellCoverSolution (fun s t=>q s t-K/6) ω 0 (C+|K/6|) := by
  intro z hz
  obtain ⟨reg,eq,v,a,b⟩:=h z hz
  have s:=Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2
  refine ⟨reg.sub contDiffAt_const,by rw [shell_operator_center,eq,sub_self],
    (abs_sub _ _).trans (add_le_add_right v _),?_,?_⟩
  · rw [deriv_sub_const];linarith [abs_nonneg (K/6)]
  · rw [deriv_sub_const];nlinarith [mul_nonneg (abs_nonneg (K/6)) s.le]

/-- The two Cartesian derivative readings of a joint C¹ angular function
are its ordinary colatitude and longitude derivatives. -/
theorem shell_coordinate_slopes (f : ℝ → ℝ → ℝ) (z : ℝ × ℝ)
    (df : DifferentiableAt ℝ (Function.uncurry f) z) :
    fderiv ℝ (Function.uncurry f) z (1,0)=deriv (fun s=>f s z.2) z.1 ∧
    fderiv ℝ (Function.uncurry f) z (0,1)=deriv (f z.1) z.2 := by
  have a : HasDerivAt (fun s=>(s,z.2)) (1,0) z.1:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have b : HasDerivAt (fun t=>(z.1,t)) (0,1) z.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact ⟨(df.hasFDerivAt.comp_hasDerivAt z.1 a).deriv.symm,(df.hasFDerivAt.comp_hasDerivAt z.2 b).deriv.symm⟩

/-- Continuity of both coordinate slopes on the entire open angular cover,
with no uniform second derivative hypothesis. -/
theorem shell_cover_slopes_continuous {f : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution f ω K C) :
    ContinuousOn (fun z : ℝ × ℝ=>deriv (fun s=>f s z.2) z.1) shellStrip ∧
    ContinuousOn (fun z : ℝ × ℝ=>deriv (f z.1) z.2) shellStrip := by
  have read (v : ℝ × ℝ) : ContinuousOn (fun z=>fderiv ℝ (Function.uncurry f) z v) shellStrip:=by
    intro z hz
    exact ((((h z hz).1.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply (differentiableAt_const v)).continuousAt.continuousWithinAt
  have eq (z) (hz : z∈shellStrip):=shell_coordinate_slopes f z ((h z hz).1.differentiableAt (by decide))
  exact ⟨(read (1,0)).congr fun z hz=>(eq z hz).1.symm,(read (0,1)).congr fun z hz=>(eq z hz).2.symm⟩

/-- The unsigned square density for longitude, including spherical area. -/
def shellSquare (f : ℝ → ℝ → ℝ) (z : ℝ × ℝ) := Real.sin z.1*(deriv (f z.1) z.2)^2

/-- The weighted square density is continuous and nonnegative throughout
the open strip. -/
theorem shell_square_continuous {f : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution f ω K C) :
    ContinuousOn (shellSquare f) shellStrip ∧ ∀ z∈shellStrip,0≤shellSquare f z :=
  ⟨(Real.continuous_sin.comp continuous_fst).continuousOn.mul ((shell_cover_slopes_continuous h).2.pow 2),
    fun z hz=>mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).le (sq_nonneg _)⟩
end
end Ericksen.Plane.Dilation
