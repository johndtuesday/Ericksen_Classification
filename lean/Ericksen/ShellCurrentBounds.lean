import Ericksen.ShellStripExhaustion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- A uniform bound for the two fluxes of the first angular multiplier.
The polar flux costs sin²θ, while the apparent inverse sine in the
longitude flux cancels against the given bound for the longitude slope. -/
theorem shell_current_bounds {f : ℝ → ℝ → ℝ} {ω K C : ℝ} (h : shellCoverSolution f ω K C)
    (z : ℝ × ℝ) (hz : z∈shellStrip) :
    |(shellCurrents f ω z).1|≤C^2*Real.sin z.1^2 ∧
    |(shellCurrents f ω z).2|≤(8+ω^2)*C^2 := by
  obtain ⟨reg,_,val,dt,dp⟩:=h z hz
  let S:=Real.sin z.1;let T:=deriv (fun s=>f s z.2) z.1;let P:=deriv (f z.1) z.2
  have hs : 0<S:=Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2
  have s1 : S≤1:=Real.sin_le_one _
  have c:=le_trans (abs_nonneg _) val
  have pp : |P|≤C:=dp.trans (mul_le_of_le_one_right c s1)
  have ts : T^2≤C^2:=(sq_le_sq.mpr (by simpa [abs_of_nonneg c] using dt))
  have fs : f z.1 z.2^2≤C^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg c] using val)
  have ps : P^2≤C^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg c] using pp)
  have pk : (P/S)^2≤C^2:=by
    apply sq_le_sq.mpr;rw [abs_div,abs_of_pos hs,abs_of_nonneg c];exact (div_le_iff₀ hs).mpr dp
  obtain ⟨t,p⟩:=shell_coordinate_slopes f z (reg.differentiableAt (by decide))
  simp only [shellCurrents,t,p]
  change |S*T*P|≤C^2*S^2 ∧ |1/2*S*(6*f z.1 z.2^2-T^2+((S^2)⁻¹+ω^2)*P^2)|≤_
  constructor
  · rw [abs_mul,abs_mul,abs_of_pos hs]
    calc S * |T| * |P| ≤ S*C*(C*S) := mul_le_mul (mul_le_mul_of_nonneg_left dt hs.le) dp (abs_nonneg _) (mul_nonneg hs.le c)
         _ = _ := by ring
  · let b:=6*f z.1 z.2^2-T^2+((S^2)⁻¹+ω^2)*P^2
    have split : ((S^2)⁻¹+ω^2)*P^2=(P/S)^2+ω^2*P^2:=by field_simp [hs.ne'];ring
    have ab : |b|≤(8+ω^2)*C^2:=by
      dsimp [b];rw [split,abs_le]
      constructor <;> nlinarith [sq_nonneg (P/S),sq_nonneg (f z.1 z.2),sq_nonneg T,mul_nonneg (sq_nonneg ω) (sq_nonneg P),mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr ps),mul_nonneg (sq_nonneg ω) (sq_nonneg C)]
    rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤1/2*S by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg b) (by linarith)).trans ab

/-- Oriented four-edge flux of a two-component angular current on the
rectangle with cuts δ and lifted half-width L. -/
def shellBoundary (J : ℝ × ℝ → ℝ × ℝ) (δ L : ℝ) : ℝ :=
  (((∫ s in δ..Real.pi-δ,(J (s,L)).2)-∫ s in δ..Real.pi-δ,(J (s,-L)).2)+
    ∫ t in -L..L,(J (Real.pi-δ,t)).1)-∫ t in -L..L,(J (δ,t)).1

/-- Exact boundary-cost estimate on a finite rectangle. The polar term
contains the lifted longitude length and the square of the pole weight. -/
theorem shell_boundary_bound (J : ℝ × ℝ → ℝ × ℝ) (A B δ L : ℝ)
    (ha : 0≤A) (hb : 0≤B) (hd : 0<δ) (width : δ≤Real.pi-δ) (hl : 0≤L)
    (bounds : ∀ z∈shellStrip,|(J z).1|≤A*Real.sin z.1^2 ∧ |(J z).2|≤B) :
    |shellBoundary J δ L|≤2*Real.pi*B+4*A*(L*Real.sin δ^2) := by
  have horiz (t : ℝ) : |∫ s in δ..Real.pi-δ,(J (s,t)).2|≤Real.pi*B:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun s=>(J (s,t)).2) (a:=δ) (b:=Real.pi-δ) (C:=B) (fun s hs=>by
      rw [uIoc_of_le width] at hs
      exact (bounds (s,t) ⟨⟨lt_trans hd hs.1,by linarith [hs.2]⟩,mem_univ _⟩).2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr width)] at h
    nlinarith [mul_nonneg hd.le hb]
  have vert (s : ℝ) (hs : s∈Ioo 0 Real.pi) : |∫ t in -L..L,(J (s,t)).1|≤2*A*(L*Real.sin s^2):=by
    have k:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t=>(J (s,t)).1) (a:=-L) (b:=L) (C:=A*Real.sin s^2)
      (fun t _=>(bounds (s,t) ⟨hs,mem_univ _⟩).1)
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤L- -L)] at k;linarith
  have lo:=vert δ ⟨hd,by linarith⟩
  have hi:=vert (Real.pi-δ) ⟨by linarith,by linarith⟩
  rw [Real.sin_pi_sub] at hi
  unfold shellBoundary
  let u:=∫ s in δ..Real.pi-δ,(J (s,L)).2
  let v:=∫ s in δ..Real.pi-δ,(J (s,-L)).2
  let w:=∫ t in -L..L,(J (Real.pi-δ,t)).1
  let k:=∫ t in -L..L,(J (δ,t)).1
  change |u-v+w-k|≤_
  have x : |u|≤Real.pi*B:=horiz L
  have y : |v|≤Real.pi*B:=horiz (-L)
  change |w|≤_ at hi
  change |k|≤_ at lo
  linarith only [abs_sub (u-v+w) k,abs_add_le (u-v) w,abs_sub u v,x,y,hi,lo]
end
end Ericksen.Plane.Dilation
