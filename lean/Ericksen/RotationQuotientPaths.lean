import Ericksen.KillingSectionGram
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory
noncomputable section

/-- Normalized rotational quotient length of a smooth half-plane path in
the physical radial and axial coordinates. -/
def rotationArcLength (ω : ℝ) (f : ℝ → ℝ × ℝ) :=
  ∫ t in (0:ℝ)..1,Real.sqrt ((deriv f t).1^2+(deriv f t).2^2)/(|ω| *(f t).1)

/-- Lengths of piecewise C¹ paths in the open rotational half-plane.
Only values on the parameter interval must stay at positive radius. -/
inductive RotationWalk (ω : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → Prop where
  | arc (f : ℝ → ℝ × ℝ) (reg : ContDiff ℝ 1 f) (inside : ∀ t∈Icc (0:ℝ) 1,0<(f t).1) :
      RotationWalk ω (f 0) (f 1) (rotationArcLength ω f)
  | append {a b c L M} : RotationWalk ω a b L → RotationWalk ω b c M → RotationWalk ω a c (L+M)
  | reverse {a b L} : RotationWalk ω a b L → RotationWalk ω b a L

/-- A radial path between exp(a) and exp(b) at constant axial height has
length |b−a|/|ω|. The logarithmic parametrization has constant measured speed. -/
theorem rotation_radial_walk (ω a b z : ℝ) (_ho : ω≠0) :
    RotationWalk ω (Real.exp a,z) (Real.exp b,z) (|b-a|/|ω|) := by
  let f:=fun t : ℝ=>(Real.exp (a+t*(b-a)),z)
  have cf : ContDiff ℝ 1 f := (contDiff_const.add (contDiff_id.mul contDiff_const)).exp.prodMk contDiff_const
  have vel (t : ℝ) : deriv f t=(Real.exp (a+t*(b-a))*(b-a),0) := by
    have d:=((((hasDerivAt_id t).mul_const (b-a)).const_add a).exp.prodMk (hasDerivAt_const t z)).deriv
    simpa [f] using d
  have len : rotationArcLength ω f=|b-a|/|ω| := by
    unfold rotationArcLength
    simp_rw [vel]
    simp [f,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have w:=RotationWalk.arc (ω:=ω) f cf (fun t _=>Real.exp_pos _)
  simpa [len,f] using w

/-- Axial displacement at fixed radius costs its Euclidean length divided
by |ω|r. -/
theorem rotation_axial_walk (ω r z : ℝ) (hr : 0<r) :
    RotationWalk ω (r,0) (r,z) (|z|/(|ω| *r)) := by
  let f:=fun t : ℝ=>(r,t*z)
  have cf : ContDiff ℝ 1 f:=contDiff_const.prodMk (contDiff_id.mul contDiff_const)
  have vel (t : ℝ) : deriv f t=(0,z):=by
    simpa [f] using ((hasDerivAt_const t r).prodMk ((hasDerivAt_id t).mul_const z)).deriv
  have len : rotationArcLength ω f=|z|/(|ω| *r) := by
    unfold rotationArcLength;simp_rw [vel];simp [f,Real.sqrt_sq_eq_abs]
  have w:=RotationWalk.arc (ω:=ω) f cf (fun _ _=>hr)
  simpa [len,f] using w

/-- The physical half-plane ball, expressed by strict accessibility by
finite piecewise C¹ paths in its actual normalized metric. -/
def rotationReachBall (ω R : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ L,RotationWalk ω (1,0) p L ∧ L<R}

/-- A box of axial width exp(n) lies in a length ball whose radius grows
only linearly in n. The witness is radial, axial, and radial again. -/
theorem rotation_box_reachable {ω n : ℝ} (ho : ω≠0) (hn : 1≤n) :
    Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) (Real.exp n) ⊆ rotationReachBall ω ((2*n+2)/|ω|) := by
  rintro ⟨r,z⟩ ⟨⟨hr,hr'⟩,⟨hz,hz'⟩⟩
  have pos : 0<r:=zero_lt_one.trans_le hr
  have a:=rotation_radial_walk ω 0 n 0 ho
  have b:=rotation_axial_walk ω (Real.exp n) z (Real.exp_pos _)
  have c:=rotation_radial_walk ω n (Real.log r) z ho
  rw [Real.exp_zero] at a
  rw [Real.exp_log pos] at c
  refine ⟨_,(a.append b).append c,?_⟩
  have leN : Real.log r≤n := (Real.log_le_sub_one_of_pos pos).trans (by linarith)
  have logpos:=Real.log_nonneg hr
  have zbound : |z|/(|ω| * Real.exp n)≤1/|ω| := by
    rw [abs_of_nonneg hz,div_le_div_iff₀ (mul_pos (abs_pos.mpr ho) (Real.exp_pos _)) (abs_pos.mpr ho)]
    nlinarith only [mul_le_mul_of_nonneg_right hz' (abs_nonneg ω)]
  rw [sub_zero,abs_of_nonneg (by linarith : 0≤n),abs_of_nonpos (sub_nonpos.mpr leN)]
  apply (add_le_add_right (add_le_add_left zbound _) _).trans_lt
  rw [←add_div,←add_div,div_lt_div_iff_of_pos_right (abs_pos.mpr ho)];linarith
end
end Ericksen.OneTwist
