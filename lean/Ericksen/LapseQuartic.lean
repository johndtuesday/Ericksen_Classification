import Ericksen.OneTwistTransport
import Mathlib.RingTheory.Derivation.Basic

namespace Ericksen.OneTwist
noncomputable section
variable {R : Type*} [CommRing R]

/-- A quartic relation in a varying transverse coordinate has zero coefficients
if they are constant under the transverse derivative. Regularity only concerns
the coordinate derivative and nonzero natural scalars; the ring may have zero divisors. -/
theorem lapse_quartic_coefficients (Y : Derivation ℤ R R) {Z A B C D : R}
    (moving : IsLeftRegular (Y Z)) (char : ∀ n : ℕ, n≠0 → IsLeftRegular (n:R))
    (a : Y A=0) (b : Y B=0) (c : Y C=0) (d : Y D=0)
    (poly : A*Z^4 + B*Z^3 + C*Z^2 + D=0) : A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
  have e₁ := congrArg Y poly
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    a,b,c,d,map_zero,mul_zero,zero_add,add_zero] at e₁
  have h₁ : 4*A*Z^3+3*B*Z^2+2*C*Z=0 := moving.mul_left_eq_zero_iff.mp (by linear_combination e₁)
  have n2 : Y (2:R)=0 := Y.map_natCast 2
  have n3 : Y (3:R)=0 := Y.map_natCast 3
  have n4 : Y (4:R)=0 := Y.map_natCast 4
  have n6 : Y (6:R)=0 := Y.map_natCast 6
  have n12 : Y (12:R)=0 := Y.map_natCast 12
  have n24 : Y (24:R)=0 := Y.map_natCast 24
  have e₂ := congrArg Y h₁
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    a,b,c,n4,n3,n2,map_zero,mul_zero,zero_mul,zero_add,add_zero] at e₂
  have h₂ : 12*A*Z^2+6*B*Z+2*C=0 := moving.mul_left_eq_zero_iff.mp (by linear_combination e₂)
  have e₃ := congrArg Y h₂
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    a,b,c,n12,n6,n2,map_zero,mul_zero,zero_mul,zero_add,add_zero] at e₃
  have h₃ : 24*A*Z+6*B=0 := moving.mul_left_eq_zero_iff.mp (by linear_combination e₃)
  have e₄ := congrArg Y h₃
  simp only [map_add,Derivation.leibniz,smul_eq_mul,a,b,n24,n6,map_zero,mul_zero,
    zero_mul,zero_add,add_zero] at e₄
  have h₄ : (24:R)*A=0 := moving.mul_left_eq_zero_iff.mp (by linear_combination e₄)
  have za := (char 24 (by decide)).mul_left_eq_zero_iff.mp h₄
  have zb := (char 6 (by decide)).mul_left_eq_zero_iff.mp (by simpa [za] using h₃)
  have zc := (char 2 (by decide)).mul_left_eq_zero_iff.mp (by simpa [za,zb] using h₂)
  exact ⟨za,zb,zc,by simpa [za,zb,zc] using poly⟩

/-- The mixed Ricci identity already gives a quadratic first integral for q Z_y.
No hypothesis on the sign or vanishing of v_x, its derivative, or Z_yy is used. -/
theorem lapse_quadratic_integral (Y : Derivation ℤ R R) {Z I q m n : R}
    (unit : Z*I=1) (reg : IsLeftRegular Z) (cq : Y q=0) (cm : Y m=0) (cn : Y n=0)
    (ode : q*Z*Y (Y Z)=(2*q*Y Z-m*Z-2*n)*Y Z) :
    ∃ C : R, Y C=0 ∧ q*Y Z=C*Z^2+m*Z+n := by
  let C := (q*Y Z-m*Z-n)*I^2
  have ident : q*Y Z=C*Z^2+m*Z+n := by
    dsimp [C]; linear_combination -(q*Y Z-m*Z-n)*(Z*I+1)*unit
  have diff := congrArg Y ident
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    cq,cm,cn,mul_zero,zero_add,add_zero] at diff
  refine ⟨C,(reg.pow 3).mul_left_eq_zero_iff.mp ?_,ident⟩
  linear_combination ode - Z*diff + 2*(Y Z)*ident

/-- Combining the mixed first integral with the diagonal curvature equation
forces both the inverse-square and cubic coefficients to vanish wherever Z varies. -/
theorem lapse_diagonal_coefficients (Y : Derivation ℤ R R) {Z I q m n K A H : R}
    (unit : Z*I=1) (reg : IsLeftRegular Z) (moving : IsLeftRegular (Y Z))
    (char : ∀ k : ℕ,k≠0 → IsLeftRegular (k:R)) (red : ∀ f : R,f^2=0 → f=0)
    (rq : IsLeftRegular q) (rk : IsLeftRegular K) (cq : Y q=0) (cm : Y m=0) (cn : Y n=0)
    (ck : Y K=0) (ca : Y A=0) (ch : Y H=0)
    (ode : q*Z*Y (Y Z)=(2*q*Y Z-m*Z-2*n)*Y Z)
    (diag : K*(2*Z*Y (Y Z)-(Y Z)^2)=Z^2*(A*Z+H)) :
    A=0 ∧ q*Y Z=m*Z := by
  obtain ⟨C,cC,ident⟩ := lapse_quadratic_integral Y unit reg cq cm cn ode
  have diff := congrArg Y ident
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    cq,cC,cm,cn,mul_zero,zero_add,add_zero] at diff
  let L := C*Z^2+m*Z+n
  have poly : (K*(3*C^2))*Z^4+(K*(4*C*m)-q^2*A)*Z^3+
      (K*(m^2+2*C*n)-q^2*H)*Z^2+(-K*n^2)=0 := by
    linear_combination q^2*diag - 2*K*q*Z*diff + K*(q*Y Z+L-2*Z*(2*C*Z+m))*ident
  have n2 : Y (2:R)=0 := Y.map_natCast 2
  have n3 : Y (3:R)=0 := Y.map_natCast 3
  have n4 : Y (4:R)=0 := Y.map_natCast 4
  obtain ⟨top,cubic,_,bottom⟩ := lapse_quartic_coefficients Y moving char
    (A:=K*(3*C^2)) (B:=K*(4*C*m)-q^2*A) (C:=K*(m^2+2*C*n)-q^2*H) (D:=-K*n^2)
    (by simp [Derivation.leibniz,Derivation.leibniz_pow,ck,cC,n3])
    (by simp [Derivation.leibniz,Derivation.leibniz_pow,ck,cC,cm,cq,ca,n4])
    (by simp [Derivation.leibniz,Derivation.leibniz_pow,ck,cC,cm,cn,cq,ch,n2])
    (by simp [Derivation.leibniz,Derivation.leibniz_pow,ck,cn]) poly
  have zC := red C ((char 3 (by decide)).mul_left_eq_zero_iff.mp (rk.mul_left_eq_zero_iff.mp top))
  have zn := red n (rk.mul_left_eq_zero_iff.mp (by simpa using bottom))
  exact ⟨(rq.pow 2).mul_left_eq_zero_iff.mp (by simpa [zC] using cubic),by simpa [zC,zn] using ident⟩

end
end Ericksen.OneTwist
