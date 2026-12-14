import Ericksen.ProperLeafEliminant
namespace Ericksen.OneTwist
noncomputable section

/-- Integrating (N8) introduces an arbitrary constant c. After clearing
the gap and the signed radius from the squared (N9), the two equations
force the displayed polynomial for that same c. No choice of gap sign enters. -/
theorem proper_leaf_clear_radicals {α d m c v h e P N r Q D : ℝ}
    (radius : r^2*h=d) (primitive : Q=c-2*α*r*e) (gap : P=D^2*h^2)
    (work : Q*D^3*h=2*m*α*v*r*N) :
    ((c^2*h+4*α^2*d*e^2)*P^3-4*m^2*α^2*v^2*d*N^2*h^4)^2=
      16*c^2*α^2*d*h*e^2*P^6 := by
  have sq : Q^2*P^3=(2*m*α*v*r*N)^2*h^4 := by rw [←work,gap];ring
  have left : Q^2*h=c^2*h+4*α^2*d*e^2-4*c*α*r*h*e := by rw [←radius,primitive];ring
  have right : Q^2*h*P^3=4*m^2*α^2*v^2*d*N^2*h^4 := by
    rw [←radius];linear_combination h*sq
  have diff : (c^2*h+4*α^2*d*e^2)*P^3-4*m^2*α^2*v^2*d*N^2*h^4=4*c*α*r*h*e*P^3 := by
    linear_combination right-P^3*left
  rw [diff,←radius];ring

/-- Differentiating the discriminant cancels the highest powers of the
trace in (N9). The remaining contraction involves only F and F′. -/
theorem proper_leaf_contraction_cancellation {α ex ez x f f' D D' Q m : ℝ}
    (sx : ex^2=1) (sz : ez^2=1) (nz : D≠0) :
    let d:=ex*ez
    let K:=x^2+d
    let T:=ex*(α+K*f)
    let T':=ex*(2*x*f+K*f')
    D^2=T^2-4*d*α*f →
    D*D'=T*T'-2*d*α*f' →
    Q=m*(-α*D'/D^2-(ex+ez*x^2)/2*((T'*D-T*D')/D^2)) →
    Q*D^3=2*m*α*x*(f*(K*f-α)-α*x*f') := by
  intro d K T dt gap jet read
  have eq : Q*D^3=m*(-α*(D*D')-(ex+ez*x^2)/2*(dt*D^2-T*(D*D'))) := by
    rw [read]
    field_simp [nz]
    ring
  rw [eq,jet,gap]
  dsimp only [dt,T,K,d]
  rcases sq_eq_one_iff.mp sx with e|e <;> rcases sq_eq_one_iff.mp sz with z|z <;> rw [e,z] <;> ring

/-- With the real parameter v=x/r the discriminant and (N9) become
polynomial numerators. These identities use only r²(s−v²)=d. -/
theorem proper_leaf_scaled_rows {α d s A B m c v r Q D f' : ℝ} (rn : r≠0) :
    let x:=v*r
    let f:=A+B*v
    let h:=s-v^2
    let K:=x^2+d
    r^2*h=d → f'*r^3=B*s*d → Q=c-2*α*r*(A*v+s*B) →
    D^2=(α+K*f)^2-4*d*α*f →
    Q*D^3=2*m*α*x*(f*(K*f-α)-α*x*f') →
    properLeafResidual α d s A B m c v=0 := by
  intro x f h K radius slope prim gap work
  have kr : K=s*r^2 := by dsimp [K,x];rw [←radius];dsimp only [h];ring
  have kh : K*h=s*d := by rw [kr,←radius];ring
  have pg : properGapNumerator α d s h f=D^2*h^2 := by
    unfold properGapNumerator
    rw [←kh,gap];ring
  have dh : x*f'*h=B*s*v*h^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 rn)
    dsimp only [x]
    calc
      _ = (f'*r^3)*v*h := by ring
      _ = _ := by rw [slope,←radius];ring
  have num : (f*(K*f-α)-α*x*f')*h=properWorkNumerator α d s B h f v := by
    unfold properWorkNumerator
    linear_combination f^2*kh-α*dh
  have nw : Q*D^3*h=2*m*α*v*r*properWorkNumerator α d s B h f v := by rw [work,←num];dsimp only [x];ring
  exact sub_eq_zero.mpr (proper_leaf_clear_radicals radius prim pg nw)
end
end Ericksen.OneTwist
