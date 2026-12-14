import Ericksen.PressureOrbitCoefficient

namespace Ericksen.Plane.CylinderModes
noncomputable section

/-- Scaling every strain coefficient and the spectral parameter by the axial
squared stretch scales the determinant coefficient cubically. -/
theorem pressure_pencil_scale (d m n h z W V X Y T Z u : ℝ) :
    pressurePencilCoeff (d*m) (d*n) (d*h) (d*z) (d*W) (d*V) (d*X) (d*Y) (d*T) (d*Z) (d*u) =
      d^3*pressurePencilCoeff m n h z W V X Y T Z u := by
  unfold pressurePencilCoeff; ring

/-- The two pencil evaluations, trace, eikonal and two measured stresses
give all five manuscript identities once the axial height correction is known.
All entries here are in units of the axial squared stretch. -/
theorem pressure_balance_elimination {a c p E b e f x y t z : ℝ} (nc : c≠0)
    (pencil : ∀ μ,pressurePencilCoeff (a+c*p^2) c (c*p) 1 (E+p*c*b) (c*b) x y t z μ=0)
    (trace : x+y+z=0) (orbit : c*z+4*y-(c*b)^2=0)
    (front : 4*t+c*f=0)
    (back : 4*((E+p*c*b)*(c*b)-t-(c*p)*z)+((c*p)*(e+p*c*f)-(a+c*p^2)*(c*f))=0)
    (height : c*e+4*y=0) :
    InwardPressureJet a c p E b (y/(2*c)) ((t-p*y)/(2*c)) e f := by
  let K := y/(2*c)
  let J := (t-p*y)/(2*c)
  have yh : y=2*c*K := by dsimp [K]; field_simp
  have th : t=2*c*(J+p*K) := by dsimp [J,K]; field_simp
  have zh : z=c*b^2+e := by
    apply mul_left_cancel₀ nc (b:=z) (c:=c*b^2+e)
    linear_combination orbit-height
  have xh : x= -y-z := by linarith
  have vol : e= -8*K := by
    apply mul_left_cancel₀ nc (b:=e) (c:= -8*K)
    linear_combination height-4*yh
  have schur := pencil 1; have det := pencil 0
  unfold pressurePencilCoeff at schur det
  rw [xh,yh,th,zh] at det
  rw [zh] at schur
  refine ⟨vol,?_,?_,?_,?_⟩
  · simp only [inwardSchurNumerator,inwardPressureDelta]
    linear_combination schur
  · change 4*c*p*J=_
    apply mul_left_cancel₀ nc
    change c*(4*c*p*J)=c*(-(6*a+2*c*(1+p^2)-8)*K-E^2-c*b^2)
    linear_combination -det+(a*c-c)*vol
  · change f+8*(p*K+J)=0
    apply (mul_eq_zero.mp (show c*(f+8*(p*K+J))=0 by linear_combination front-4*th)).resolve_left nc
  · change 4*(2*J-6*p*K-E*b)+a*f-p*e=0
    apply (mul_eq_zero.mp (show c*(4*(2*J-6*p*K-E*b)+a*f-p*e)=0 by
      rw [th,zh] at back
      linear_combination -back-4*c*p*vol)).resolve_left nc

/-- Restore the physical units in the five pressure-jet constraints. The
only additional scalar input is β times the axial derivative of E plus four
times the measured quadratic coefficient of the angular strain. -/
theorem pressure_from_height_balance {α β δ p E b e f X Y T Z : ℝ} (nb : β≠0) (nd : δ≠0)
    (pencil : ∀ μ,pressurePencilCoeff (α+β*p^2) β (β*p) δ (δ*E+p*β*b) (β*b) X Y T Z μ=0)
    (trace : X+Y+Z=0) (orbit : β*Z+4*δ*Y-(β*b)^2=0)
    (front : 4*T+β*f=0)
    (back : 4*((δ*E+p*β*b)*(β*b)-δ*T-β*p*Z)+(β*p*(δ*e+p*β*f)-(α+β*p^2)*(β*f))=0)
    (height : β*e+4*Y=0) :
    ∃ K J,InwardPressureJet (α/δ) (β/δ) p E b K J e f := by
  let a := α/δ; let c := β/δ
  let x := X/δ; let y := Y/δ; let t := T/δ; let z := Z/δ
  have scale (q : ℝ) : δ*(q/δ)=q := by field_simp
  have poly (μ : ℝ) := pressure_pencil_scale δ (a+c*p^2) c (c*p) 1 (E+p*c*b) (c*b) x y t z μ
  simp only [a,c,x,y,t,z,mul_add,←mul_assoc,scale,mul_one,show δ*p*(β/δ)=p*β by field_simp; ring] at poly
  refine ⟨_,_,pressure_balance_elimination (a:=a) (c:=c) (x:=x) (y:=y) (t:=t) (z:=z) (div_ne_zero nb nd) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro μ
    exact (mul_eq_zero.mp ((poly μ).symm.trans (pencil (δ*μ)))).resolve_left (pow_ne_zero _ nd)
  · dsimp [x,y,z]; field_simp; linear_combination trace
  · dsimp [c,z,y]; field_simp; linear_combination δ^3*orbit
  · dsimp [t,c]; field_simp; linear_combination front
  · dsimp [a,c,t,z]; field_simp; linear_combination δ^5*back
  · dsimp [c,y]; field_simp; linear_combination height

end
end Ericksen.Plane.CylinderModes
