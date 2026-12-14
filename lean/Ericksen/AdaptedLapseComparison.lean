import Ericksen.ChartExponentialRates
import Ericksen.PairedLapseCurvature

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Plane
noncomputable section

/-- The three measured Ricci equations and the cleared diagonal comparison
in the adapted leaf chart. On an open restricted locus where u_y cancels,
they actually give u_y = 0. Only the two displayed curvature coefficients
and the shear derivative q are required to cancel. -/
theorem adapted_lapse_comparison {z : V} {U : Set V} (op : IsOpen U)
    (u v Q : chartGermRing z U) (k c h : ℝ)
    (hk : k≠0) (hc : c≠0) :
    let T := chartDerivative op 0
    let X := chartDerivative op 1
    let Y := chartDerivative op 2
    let q := X Q
    let a := X v
    let b := T v
    let Z := chartExp (2*u-v)
    let B := chartExp v
    let E := chartExp (2*u)
    let K := chartConstant (z:=z) U k
    let C := chartConstant (z:=z) U c
    let H₀ := chartConstant (z:=z) U h
    Y v=0 → Y Q=0 → IsLeftRegular (Y u) → IsLeftRegular q →
    X (Y u)=(-2*X u+a)*Y u →
    T (Y u)-Q*Y (Y u)=(2*(T u-Q*Y u)+3*b)*Y u →
    q*Y u-a*(T u-Q*Y u)+b*X u-T a-2*a*b=0 →
    K*(2*Z*Y (Y Z)-(Y Z)^2)+4*Z^2*C*B^3*X B*X E =
      4*Z^2*H₀*B^2*(B^2*q)^2 →
    Y u=0 := by
  intro T X Y q a b Z B E K C H₀ yv yQ ru rq ricX ricD ric diag
  have tx := chart_partials_commute (z:=z) op 2 0
  have xy := chart_partials_commute (z:=z) op 2 1
  have ya : Y a=0 := by change Y (X v)=0;rw [xy,yv,map_zero]
  have yb : Y b=0 := by change Y (T v)=0;rw [tx,yv,map_zero]
  have yq : Y q=0 := by change Y (X Q)=0;rw [xy,yQ,map_zero]
  have n₂ (D : Derivation ℤ (chartGermRing z U) (chartGermRing z U)) : D (2:_)=0 := D.map_natCast 2
  have n₄ : Y (4:_)=0 := Y.map_natCast 4
  have rate (i : Fin 3) : chartDerivative op i Z=Z*(2*chartDerivative op i u-chartDerivative op i v) := by
    rw [show Z=chartExp (2*u-v) from rfl,chart_exp_rate,map_sub,Derivation.leibniz]
    simp [n₂,smul_eq_mul]
  have zY : Y Z=2*Z*Y u := by rw [rate 2,yv];ring
  have zX : X Z=Z*(2*X u-a) := rate 1
  have zD : T Z-Q*Y Z=Z*(2*(T u-Q*Y u)-b) := by rw [rate 0,zY];change _=Z*(2*(T u-Q*Y u)-T v);ring
  have yB : Y B=0 := by rw [show B=chartExp v from rfl,chart_exp_rate,yv,mul_zero]
  have xB : X B=B*a := chart_exp_rate op 1 v
  have Eeq : E=B*Z := by change chartExp (2*u)=chartExp v*chartExp (2*u-v);rw [←chart_exp_add];congr 1;ring
  have xE : X E=B*X Z+Z*(B*a) := by rw [Eeq,Derivation.leibniz,xB];rfl
  let L := -(4*C*B^5)
  let H := 4*H₀*B^6*q^2+L*a*X Z
  have yK : Y K=0 := chart_constant_rate op 2 k
  have yC : Y C=0 := chart_constant_rate op 2 c
  have yh : Y H₀=0 := chart_constant_rate op 2 h
  have yL : Y L=0 := by dsimp only [L];simp [Derivation.leibniz,Derivation.leibniz_pow,yC,yB,n₄]
  have yH (sep : Y (X Z)=0) : Y H=0 := by
    dsimp only [H];simp [Derivation.leibniz,Derivation.leibniz_pow,n₄,yh,yL,ya,sep,yB,yq]
  have rK : IsLeftRegular K := chart_reading_regular (f:=fun _ => k) (.of_forall fun _ => hk)
  have rC : IsLeftRegular C := chart_reading_regular (f:=fun _ => c) (.of_forall fun _ => hc)
  have rL : IsLeftRegular L := by
    change IsLeftRegular (-(4*C*B^5))
    intro x y eq
    apply ((chart_natural_regular 4 (by decide)).mul rC).mul ((chart_exp_regular v).pow 5)
    simpa only [neg_mul,neg_inj] using eq
  have regZ := chart_exp_regular (2*u-v)
  have moving : IsLeftRegular (Y Z) := by rw [zY];exact ((chart_natural_regular 2 (by decide)).mul regZ).mul ru
  have clear : K*(2*Z*Y (Y Z)-(Y Z)^2)=Z^2*((L*a^2)*Z+H) := by
    rw [xE,xB] at diag;dsimp only [L,H];linear_combination diag
  have van := lapse_moving_locus_zero T X Y tx xy (chart_exp_unit (2*u-v)) regZ moving
    chart_natural_regular chart_square_zero rq rK rL yK yL yH yQ ya yb yq zY zX zD ricX ricD ric clear
  rw [zY] at van
  exact ((chart_natural_regular 2 (by decide)).mul regZ).mul_left_eq_zero_iff.mp van

end
end Ericksen.OneTwist
