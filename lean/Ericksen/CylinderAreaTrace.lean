import Ericksen.CommutingCylinderPair
import Ericksen.VariablePolynomialReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Polynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
noncomputable section

/-- Tangential determinant and physical trace on the nonunit angular
column, computed from the measured unit director in the tangent plane. -/
theorem cylinder_tangential_spectrum {Z W m : V} {s : ℝ} (ns : s≠0)
    (zz : dot Z Z=1) (zw : dot Z W=0) (nw : dot W W≠0)
    (unit : dot m m=1) (tan : ∃ a b : ℝ,m=a • Z+b • W) (J : V →L[ℝ] V)
    (metric : ∀ v w,dot (J v) (J w)=s⁻¹*dot v w+(s^2-s⁻¹)*dot m v*dot m w) :
    let E:=dot (J Z) (J Z);let F:=dot (J Z) (J W);let H:=dot (J W) (J W)
    E*H-F^2=dot W W*s ∧ E+H/dot W W=s⁻¹+s^2 := by
  obtain ⟨a,b,rfl⟩:=tan
  have wz : dot W Z=0:=(dotProduct_comm ..).trans zw
  have val (v : V) : dot (a • Z+b • W) v=a*dot Z v+b*dot W v:=by
    change dotProduct (_+_) _=_;rw [add_dotProduct,smul_dotProduct,smul_dotProduct];rfl
  have vz : dot (a • Z+b • W) Z=a:=by rw [val,zz,wz];ring
  have vw : dot (a • Z+b • W) W=b*dot W W:=by rw [val,zw];ring
  have n : a^2+b^2*dot W W=1:=by
    change dotProduct _ (_+_)=1 at unit
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul] at unit
    change a*dot (a • Z+b • W) Z+b*dot (a • Z+b • W) W=1 at unit
    rw [vz,vw] at unit;linear_combination unit
  dsimp only;rw [metric,metric,metric,vz,vw,zz,zw]
  constructor
  · field_simp [ns];linear_combination s^2*(dot W W)*(s^3-1)*n
  · field_simp [ns,nw];linear_combination s^2*(dot W W)*(s^3-1)*n

/-- If the orbit Gram is affine in squared radius with a rank-one slope,
its determinant and trace force the regular repeated eigenvalue to be
locally constant. The zero-radius evaluation is purely polynomial. -/
theorem affine_orbit_gram_return {t u : V → ℝ} {x v : V} {a b c L M N : ℝ}
    (ct : ContinuousAt t x) (active : fderiv ℝ t x v≠0) (rank : L*N=M^2)
    (laws : ∀ᶠ y in 𝓝 x,let r:=t y;let s:=u y
      0<r ∧ 0<s ∧ (a-L*r)*(c-N*r)-(b-M*r)^2=r*s ∧
        a-L*r+(c-N*r)/r=s⁻¹+s^2) :
    ∀ᶠ y in 𝓝 x,u y=u x := by
  let D:=a*c-b^2
  let E:=2*b*M-a*N-c*L
  have data : ∀ᶠ y in 𝓝 x,0<t y ∧ 0<u y ∧ t y*u y=D+E*t y ∧
      a-L*t y+(c-N*t y)/t y=(u y)⁻¹+(u y)^2:=by
    filter_upwards [laws] with y h
    obtain ⟨r,s,det,tr⟩:=h
    refine ⟨r,s,?_,tr⟩;dsimp [D,E];linear_combination -det+(t y)^2*rank
  let T : ℝ[X]:=C D+C E*X
  let P : ℝ[X]:=((C a-C L*X)*X+C c-C N*X)*X*T-X^3-T^3
  have zero:=polynomial_of_regular_reading ct active P (by
    filter_upwards [data] with y h
    obtain ⟨r,s,prod,tr⟩:=h
    simp [P,T,←prod]
    field_simp [r.ne',s.ne'] at tr
    linear_combination (t y)^2*tr)
  have ev:=congrArg (Polynomial.eval (0:ℝ)) zero
  have dz : D=0:=by simpa [P,T] using ev
  have flat:=data.mono fun y h=>show u y=E by
    apply mul_left_cancel₀ h.1.ne' (b:=u y) (c:=E);simpa only [dz,zero_add,mul_comm E] using h.2.2.1
  exact flat.mono fun _ h=>h.trans flat.self_of_nhds.symm
end
end Ericksen.Variable
