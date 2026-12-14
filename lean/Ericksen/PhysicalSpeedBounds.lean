import Ericksen.ClosedCircleBound

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Cartesian Phase Frame

private theorem square_lower (x : V) (i : Fin 3) : (x i)^2≤dot x x:=by
  simpa only [pow_two,dot] using Finset.single_le_sum (f:=fun j => x j*x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem square_upper (v : V) : dot v v≤3*‖v‖^2:=by
  have b (i : Fin 3) : (v i)^2≤‖v‖^2:=by
    have h:=norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  simp only [dot,Fin.sum_univ_three,←sq]
  linarith [b 0,b 1,b 2]

private theorem norm_le_of_squares (v : V) (k : ℝ) (pk : 0≤k) (h : dot v v≤k^2) : ‖v‖≤k:=by
  apply (pi_norm_le_iff_of_nonneg pk).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) pk).mp (by simpa using (square_lower v i).trans h)

/-- On the specified band in the original target ruler its unscaled
Cartesian orbit speeds have common strictly positive lower and finite upper
bounds, even with arbitrary axial pitch and unbounded axial coordinates. -/
theorem angular_band_speed_bounds (t : Generator 0) (o : V) (spin : t.spin≠0)
    (axis : t.rotation (t.field o)=0) (a b : ℝ) (pa : 0<a) (order : a≤b) :
    ∃ lo hi : ℝ,0<lo ∧ ∀ x,orbitRadiusSq t o x∈Icc (a^2) (b^2) → ‖t.field x‖∈Icc lo hi := by
  let ω:=dot t.spin t.spin
  have pw : 0<ω:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun h => spin (dotProduct_self_eq_zero.mp h.symm))
  have pos : 0<2*(‖t.rotation‖+1):=by positivity
  refine ⟨ω*a/(2*(‖t.rotation‖+1)),‖t.field o‖+‖t.rotation‖*b,div_pos (mul_pos pw pa) pos,?_⟩
  intro x hx
  let radial:=foot t.spin (x-o)
  have low : a≤2*‖radial‖:=by
    have h : a^2≤3*‖radial‖^2:=hx.1.trans (square_upper radial)
    nlinarith [norm_nonneg radial,sq_nonneg ‖radial‖]
  have hi : ‖radial‖≤b:=norm_le_of_squares radial b (pa.le.trans order) hx.2
  have normeq : ‖t.rotation (t.field x)‖=ω*‖radial‖:=by
    rw [centripetal_vector t o x spin axis,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos pw]
  have spinKer : t.rotation t.spin=0:=by rw [t.rotation_eq_cross,cross_self]
  have rot : t.rotation radial=t.rotation (x-o):=by
    change t.rotation ((x-o)-(height t.spin (x-o)) • t.spin)=_
    rw [map_sub,map_smul,spinKer,smul_zero,sub_zero]
  have eq : t.field x=t.field o+t.rotation radial:=by rw [rot]; simp [Generator.field,map_sub]; abel
  constructor
  · apply (div_le_iff₀ pos).mpr
    have le:=t.rotation.le_opNorm (t.field x)
    rw [normeq] at le
    nlinarith [mul_le_mul_of_nonneg_left low pw.le,norm_nonneg (t.field x)]
  · rw [eq]; exact (norm_add_le ..).trans (add_le_add_left ((t.rotation.le_opNorm radial).trans
      (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) _)

private theorem orthogonal_bound (Q : Mat) (h : Q.transpose*Q=1) (v : V) : ‖Q.mulVec v‖≤2*‖v‖:=by
  have eq : dot (Q.mulVec v) (Q.mulVec v)=dot v v:=by
    change dotProduct _ _=_; rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,h,one_mulVec]; rfl
  apply norm_le_of_squares _ _ (by positivity)
  rw [eq]; nlinarith [square_upper v,sq_nonneg ‖v‖]

private theorem diag_bound (k v : V) : ‖(diagonal k).mulVec v‖≤‖k‖*‖v‖:=by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  rw [mulVec_diagonal,norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

/-- Factor the forward gradient into an orthogonal eigenbasis, the positive
square roots of the prescribed spectrum, and an orthogonal material basis. -/
theorem spectral_rotation_factor (d : V) (pos : ∀ i,0<d i) (A Q : Mat) (ort : Q.transpose*Q=1)
    (strain : A*A.transpose=BlockStress.conjugate Q (diagonal d)) :
    ∃ W : Mat,W.transpose*W=1 ∧ Q*diagonal (fun i => Real.sqrt (d i))*W=A := by
  let r (i : Fin 3):=Real.sqrt (d i)
  let h (i : Fin 3):=(r i)⁻¹
  let D:=diagonal r
  let I:=diagonal h
  have one : D*I=1:=by
    rw [diagonal_mul_diagonal]; change diagonal (fun i => r i*(r i)⁻¹)=1
    simp [r,mul_inv_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne',diagonal_one]
  have two : I*D=1:=mul_eq_one_comm.mp one
  have square : diagonal d=D*D:=by
    rw [diagonal_mul_diagonal]; apply congrArg diagonal; funext i; exact (Real.mul_self_sqrt (pos i).le).symm
  let W:=I*Q.transpose*A
  have oq:=mul_eq_one_comm.mp ort
  have w : W*W.transpose=1:=by
    simp only [W,transpose_mul,transpose_transpose,show I.transpose=I from diagonal_transpose _]
    calc
      _=I*Q.transpose*(A*A.transpose)*Q*I:=by simp only [Matrix.mul_assoc]
      _=I*(Q.transpose*Q)*(D*D)*(Q.transpose*Q)*I:=by rw [strain,BlockStress.conjugate,square]; simp only [Matrix.mul_assoc]
      _=I*D*D*I:=by rw [ort]; simp [Matrix.mul_assoc]
      _=1:=by rw [two,one_mul,one]
  have wo:=mul_eq_one_comm.mp w
  have factor : Q*D*W=A:=by
    dsimp only [W]; calc
      _=Q*(D*I)*Q.transpose*A:=by simp only [Matrix.mul_assoc]
      _=A:=by rw [one,mul_one,oq,one_mul]
  exact ⟨W,wo,factor⟩

/-- A Cartesian matrix with the prescribed positive left Cauchy–Green
spectrum has uniform upper and inverse speed estimates in the product norm.
The constants depend only on the spectrum, uniformly over both frame rotations. -/
theorem spectral_speed_bounds (d : V) (pos : ∀ i,0<d i) :
    ∃ k : ℝ,0<k ∧ ∀ A Q : Mat,Q.transpose*Q=1 →
      A*A.transpose=BlockStress.conjugate Q (diagonal d) →
      ∀ v : V,‖A.mulVec v‖≤k*‖v‖ ∧ ‖v‖≤k*‖A.mulVec v‖ := by
  let r (i : Fin 3):=Real.sqrt (d i)
  let h (i : Fin 3):=(r i)⁻¹
  let D:=diagonal r
  let I:=diagonal h
  let k:=4*(‖r‖+‖h‖+1)
  refine ⟨k,by dsimp only [k]; positivity,?_⟩
  have one : D*I=1:=by
    rw [diagonal_mul_diagonal]; change diagonal (fun i => r i*(r i)⁻¹)=1
    simp [r,mul_inv_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne',diagonal_one]
  have two : I*D=1:=mul_eq_one_comm.mp one
  intro A Q ort strain v
  obtain ⟨W,wo,factor⟩ := spectral_rotation_factor d pos A Q ort strain
  change Q*D*W=A at factor
  have w:=mul_eq_one_comm.mp wo
  have oq:=mul_eq_one_comm.mp ort
  have envelope (Q₁ Q₂ : Mat) (d₁ : V) (q₁ : Q₁.transpose*Q₁=1) (q₂ : Q₂.transpose*Q₂=1) (x : V) :
      ‖(Q₁*diagonal d₁*Q₂).mulVec x‖≤4*‖d₁‖*‖x‖:=by
    rw [←mulVec_mulVec,←mulVec_mulVec]
    have outer:=orthogonal_bound Q₁ q₁ ((diagonal d₁).mulVec (Q₂.mulVec x))
    have mid:=diag_bound d₁ (Q₂.mulVec x)
    have inner:=mul_le_mul_of_nonneg_left (orthogonal_bound Q₂ q₂ x) (norm_nonneg d₁)
    linarith only [outer,mid,inner]
  have rev : (W.transpose*I*Q.transpose)*A=1:=by
    calc
      _=W.transpose*(I*(Q.transpose*Q)*D)*W:=by rw [←factor]; simp only [Matrix.mul_assoc]
      _=W.transpose*W:=by rw [ort,mul_one,two,mul_one]
      _=1:=wo
  have lr : 4*‖r‖≤k:=by dsimp [k]; linarith [norm_nonneg h]
  have lh : 4*‖h‖≤k:=by dsimp [k]; linarith [norm_nonneg r]
  constructor
  · exact (factor ▸ envelope Q W r ort wo v).trans (mul_le_mul_of_nonneg_right lr (norm_nonneg _))
  · have hh:=envelope W.transpose Q.transpose h (by simpa using w) (by simpa using oq) (A.mulVec v)
    rw [mulVec_mulVec,rev,one_mulVec] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right lh (norm_nonneg _))

end
end Ericksen.Plane
