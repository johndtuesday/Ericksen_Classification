import Ericksen.LapseQuartic

namespace Ericksen.OneTwist
noncomputable section
variable {R : Type*} [CommRing R]

/-- In the shared chart the mixed Ricci equations imply the single transverse
ODE in E.1. The x-jet of Z, and hence its role as a transverse constant, is
derived by commuting the measured partials. No separation ansatz is required. -/
theorem lapse_mixed_ode (T X Y : Derivation ℤ R R) {u Z Q q a b : R}
    (tx : ∀ f,Y (T f)=T (Y f)) (xy : ∀ f,Y (X f)=X (Y f))
    (yQ : Y Q=0) (ya : Y a=0) (yb : Y b=0) (yq : Y q=0)
    (zY : Y Z=2*Z*Y u) (zX : X Z=Z*(2*X u-a))
    (zD : T Z-Q*Y Z=Z*(2*(T u-Q*Y u)-b))
    (ricX : X (Y u)=(-2*X u+a)*Y u)
    (ricD : T (Y u)-Q*Y (Y u)=(2*(T u-Q*Y u)+3*b)*Y u)
    (ric : q*Y u-a*(T u-Q*Y u)+b*X u-T a-2*a*b=0) :
    Y (X Z)=0 ∧ q*Z*Y (Y Z)=(2*q*Y Z-(2*T a)*Z-2*(-b*X Z))*Y Z := by
  have n₂ (D : Derivation ℤ R R) : D (2:R)=0 := D.map_natCast 2
  have n₄ : Y (4:R)=0 := Y.map_natCast 4
  have mix : Y (X Z)=0 := by
    rw [xy, zY]
    simp only [Derivation.leibniz,smul_eq_mul,n₂,mul_zero,add_zero,zX,ricX];ring
  let W : Derivation ℤ R R := T-Q • Y
  have Wapply (f : R) : W f=T f-Q*Y f := rfl
  have normal : W Z=Z*(2*W u-b) := zD
  have pressure : W (Y u)=(2*W u+3*b)*Y u := ricD
  have normalJet : Z*W (Y Z)=(2*W Z+4*b*Z)*Y Z := by
    rw [zY];simp only [Derivation.leibniz,smul_eq_mul,n₂,mul_zero,add_zero,normal,pressure];ring
  have first : q*Y Z-a*W Z+b*X Z-(2*T a+4*a*b)*Z=0 := by
    rw [zY,normal,zX,Wapply]
    linear_combination 2*Z*ric
  have comm : Y (W Z)=W (Y Z) := by
    simp only [Wapply,map_sub,Derivation.leibniz,smul_eq_mul,tx,yQ,mul_zero,add_zero]
  have yd := congrArg Y first
  simp only [map_sub,map_add,map_zero,Derivation.leibniz,smul_eq_mul,comm,tx a,ya,yb,yq,mix,
    n₂,n₄,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at yd
  refine ⟨mix,?_⟩
  linear_combination Z*yd + a*normalJet - 2*(Y Z)*first

/-- On an open part where Z_y cancels, the mixed and diagonal equations force
v_x = 0, then its t derivative vanishes, and the first integral gives Z_y = 0.
Thus the nonzero transverse locus cannot support these equations. -/
theorem lapse_moving_locus_zero (T X Y : Derivation ℤ R R) {u Z I Q q a b K L H : R}
    (tx : ∀ f,Y (T f)=T (Y f)) (xy : ∀ f,Y (X f)=X (Y f))
    (unit : Z*I=1) (rz : IsLeftRegular Z) (moving : IsLeftRegular (Y Z))
    (char : ∀ n:ℕ,n≠0 → IsLeftRegular (n:R)) (red : ∀ f : R,f^2=0 → f=0)
    (rq : IsLeftRegular q) (rk : IsLeftRegular K) (rl : IsLeftRegular L)
    (yk : Y K=0) (yl : Y L=0) (yh : Y (X Z)=0 → Y H=0)
    (yQ : Y Q=0) (ya : Y a=0) (yb : Y b=0) (yq : Y q=0)
    (zY : Y Z=2*Z*Y u) (zX : X Z=Z*(2*X u-a))
    (zD : T Z-Q*Y Z=Z*(2*(T u-Q*Y u)-b))
    (ricX : X (Y u)=(-2*X u+a)*Y u)
    (ricD : T (Y u)-Q*Y (Y u)=(2*(T u-Q*Y u)+3*b)*Y u)
    (ric : q*Y u-a*(T u-Q*Y u)+b*X u-T a-2*a*b=0)
    (diag : K*(2*Z*Y (Y Z)-(Y Z)^2)=Z^2*((L*a^2)*Z+H)) : Y Z=0 := by
  obtain ⟨sep,ode⟩:=lapse_mixed_ode T X Y tx xy yQ ya yb yq zY zX zD ricX ricD ric
  have ny : Y (2:R)=0 := Y.map_natCast 2
  obtain ⟨cubic,pr⟩ := lapse_diagonal_coefficients Y unit rz moving char red rq rk yq
    (by simp [Derivation.leibniz,tx,ya,ny]) (by simp [Derivation.leibniz,yb,sep]) yk
    (by simp [Derivation.leibniz,Derivation.leibniz_pow,ya,yl]) (yh sep) ode diag
  have a₀ := red a (rl.mul_left_eq_zero_iff.mp cubic)
  exact rq.mul_left_eq_zero_iff.mp (by simpa [a₀] using pr)

end
end Ericksen.OneTwist
