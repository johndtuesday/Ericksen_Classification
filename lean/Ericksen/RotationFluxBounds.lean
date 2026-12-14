import Ericksen.PhysicalKillingRotation
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local
noncomputable section

/-- Quantitative two-column calculation for the actual normalized derivative.
The height entries are bounded by the spin magnitude, while the signed area
has absolute value at least b² times the square root of the share product. -/
theorem rotation_columns_bounds (s : V) {δ b : ℝ} (hd : 0<δ) (share : ∀ i,δ≤s i)
    (sum : ∑ i,s i=1) (A B C D : ℝ)
    (xx : A^2+B^2=b^2*killingSectionGram s (1,0) (1,0))
    (yy : C^2+D^2=b^2*killingSectionGram s (0,1) (0,1))
    (xy : A*C+B*D=b^2*killingSectionGram s (1,0) (0,1)) :
    |B|≤|b| ∧ |D|≤|b| ∧ (A*D-B*C)^2=b^4*(s 0*s 1*s 2) ∧
    b^2*Real.sqrt (δ^3)≤|A*D-B*C| := by
  have upper (h : ℝ × ℝ):=(killing_section_bounds s hd.le share sum h).2
  have hx:=mul_le_mul_of_nonneg_left (upper (1,0)) (sq_nonneg b)
  have hy:=mul_le_mul_of_nonneg_left (upper (0,1)) (sq_nonneg b)
  have det : (A*D-B*C)^2=b^4*(s 0*s 1*s 2):=by
    rw [←killing_section_determinant s sum]
    calc
      _=(A^2+B^2)*(C^2+D^2)-(A*C+B*D)^2:=by ring
      _=_:=by rw [xx,yy,xy];ring
  have low : δ^3≤s 0*s 1*s 2:=by
    have pair:=mul_le_mul (share 0) (share 1) hd.le (hd.le.trans (share 0))
    simpa only [pow_succ,pow_zero,one_mul] using mul_le_mul pair (share 2) hd.le
      (mul_nonneg (hd.le.trans (share 0)) (hd.le.trans (share 1)))
  have boundAbs {v : ℝ} (h : v^2≤b^2) : |v|≤|b|:=by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h
  refine ⟨boundAbs (by norm_num at hx; nlinarith [sq_nonneg A]),boundAbs (by norm_num at hy; nlinarith [sq_nonneg C]),det,?_⟩
  have sq : (b^2*Real.sqrt (δ^3))^2≤(A*D-B*C)^2:=by
    rw [mul_pow,Real.sq_sqrt (by positivity),det]
    convert mul_le_mul_of_nonneg_left low (show 0≤b^4 by positivity) using 1 <;> ring
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (show 0≤b^2*Real.sqrt (δ^3) by positivity)] using Real.sqrt_le_sqrt sq

/-- Bounds on the two entries of the physical height form and the full
Jacobian divided by the squared radius, derived from a bilinear pullback. -/
theorem rotation_normalized_readings (P : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (s : V) {δ b : ℝ}
    (hd : 0<δ) (share : ∀ i,δ≤s i) (sum : ∑ i,s i=1) (pr : 0<(P p).1) (spin : b≠0)
    (met : ∀ h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram s h k) :
    let u:=fderiv ℝ P p (1,0);let v:=fderiv ℝ P p (0,1);let r:=(P p).1
    |u.2/r|≤|b| ∧ |v.2/r|≤|b| ∧ b^2*Real.sqrt (δ^3)≤|(u.1*v.2-v.1*u.2)/r^2| := by
  intro u v r
  have m (h k : ℝ × ℝ) := (div_eq_iff (mul_ne_zero (pow_ne_zero 2 spin) (pow_ne_zero 2 pr.ne'))).mp (met h k)
  have gram (h k : ℝ × ℝ) :
      (fderiv ℝ P p h).1/r*((fderiv ℝ P p k).1/r)+(fderiv ℝ P p h).2/r*((fderiv ℝ P p k).2/r)=
        b^2*killingSectionGram s h k:=by
    have eq:=m h k
    change _=killingSectionGram s h k*(b^2*r^2) at eq
    field_simp [show r≠0 from pr.ne'];linear_combination eq
  have col:=rotation_columns_bounds s hd share sum (u.1/r) (u.2/r) (v.1/r) (v.2/r)
    (by simpa only [u,pow_two] using gram (1,0) (1,0)) (by simpa only [v,pow_two] using gram (0,1) (0,1)) (gram (1,0) (0,1))
  refine ⟨col.1,col.2.1,?_⟩
  convert col.2.2.2 using 2 <;> ring
end
end Ericksen.OneTwist
