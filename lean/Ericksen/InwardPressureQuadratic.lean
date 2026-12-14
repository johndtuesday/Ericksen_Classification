import Ericksen.InwardAxialStripAmplitude

namespace Ericksen.Plane.CylinderModes
noncomputable section

/-- Normalized determinant of the complementary two-dimensional block at the axial eigenvalue. -/
def inwardPressureDelta (a c p : ℝ) := (a-1)*(c-1)-c*p^2

/-- Common factor in the two coefficients containing the angular amplitude. -/
def inwardPressureCross (a c p : ℝ) := -3*a^2+a*c*p^2+3*a*c+3*a+c*p^2-3*c

/-- Cleared adjugate Schur numerator after subtracting the axial diagonal correction. -/
def inwardSchurNumerator (a c p E b : ℝ) :=
  (c-1)*(E+c*p*b)^2-2*c*p*(E+c*p*b)*(c*b)+(a+c*p^2-1)*(c*b)^2-inwardPressureDelta a c p*c*b^2

/-- Coefficients of the cleared pressure quadratic, in the order E², E b, b². -/
def inwardPressureCoeffs (a c p : ℝ) : ℝ×ℝ×ℝ :=
  let L := inwardPressureCross a c p
  ((1-c)*L-4*(a-c)*inwardPressureDelta a c p,2*c*p*L,-c*(a-1)*L)

/-- Evaluate an ordinary real binary quadratic specified by its three coefficients. -/
def inwardBinaryForm (u : ℝ×ℝ×ℝ) (E b : ℝ) := u.1*E^2+u.2.1*E*b+u.2.2*b^2

/-- The scale-free pressure constraints at the first inward correction. The
Schur identity is cleared by the determinant and both longitudinal laws are retained. -/
def InwardPressureJet (a c p E b H J E' b' : ℝ) : Prop :=
  E'= -8*H ∧ inwardPressureDelta a c p*E'=inwardSchurNumerator a c p E b ∧
    4*c*p*J= -(6*a+2*c*(1+p^2)-8)*H-E^2-c*b^2 ∧
    b'+8*(p*H+J)=0 ∧ 4*(2*J-6*p*H-E*b)+a*b'-p*E'=0

/-- The determinant and adjugate formulas give the reduced Schur numerator. -/
theorem inward_pressure_schur_reduction (a c p E b : ℝ) :
    (a+c*p^2-1)*(c-1)-(c*p)^2=inwardPressureDelta a c p ∧
    inwardSchurNumerator a c p E b=(c-1)*E^2-2*c*p*E*b+(a-1)*c*b^2 := by
  constructor <;> simp only [inwardSchurNumerator,inwardPressureDelta] <;> ring

/-- Elimination of the two derivatives from the longitudinal laws uses volume
and gives the combined scalar constraint on the first correction. -/
theorem inward_pressure_longitudinal {a c p E b H J E' b' : ℝ}
    (jet : InwardPressureJet a c p E b H J E' b') : 2*(1-a)*J-(4+2*a)*p*H-E*b=0 := by
  obtain ⟨vol,_,_,front,back⟩ := jet
  linear_combination (back-a*front+p*vol)/4

/-- Exact polynomial elimination gives the pressure quadratic on both measured modes. -/
theorem inward_pressure_elimination {a c p E b H J E' b' : ℝ}
    (jet : InwardPressureJet a c p E b H J E' b') :
    inwardBinaryForm (inwardPressureCoeffs a c p) E b=0 := by
  have combined := inward_pressure_longitudinal jet
  obtain ⟨vol,schur,trace,_,_⟩ := jet
  let D := inwardPressureDelta a c p
  let T := 6*a+2*c*(1+p^2)-8
  let K := (1-a)*T/2+c*p^2*(4+2*a)
  have bal : 8*D*H+inwardSchurNumerator a c p E b=0 := by
    change 8*inwardPressureDelta a c p*H+_=0
    linear_combination inwardPressureDelta a c p*vol-schur
  have poly : inwardBinaryForm (inwardPressureCoeffs a c p) E b=
      -K*inwardSchurNumerator a c p E b+4*(1-a)*D*(E^2+c*b^2)+8*c*p*D*E*b := by
    unfold K T D inwardBinaryForm inwardPressureCoeffs inwardPressureCross inwardSchurNumerator inwardPressureDelta
    ring
  rw [poly]
  linear_combination (norm := (dsimp only [K,T]; ring)) -K*bal+4*(1-a)*D*trace-8*c*p*D*combined

/-- The binary form is nonzero throughout the real mixed parameter range.
If the mixed coefficient vanishes the square coefficient equals −4(a−c)Δ. -/
theorem inward_pressure_coeffs_nonzero {a c p : ℝ} (ha : 0<a) (hc : 0<c) (hp : p≠0)
    (det : inwardPressureDelta a c p≠0) : inwardPressureCoeffs a c p≠0 := by
  intro eq
  have cross : 2*c*p*inwardPressureCross a c p=0 := congrArg (fun v : ℝ×ℝ×ℝ => v.2.1) eq
  have z : inwardPressureCross a c p=0 := (mul_eq_zero.mp cross).resolve_left (mul_ne_zero (by positivity) hp)
  have square : (1-c)*inwardPressureCross a c p-4*(a-c)*inwardPressureDelta a c p=0 :=
    congrArg Prod.fst eq
  rw [z,mul_zero,zero_sub,neg_eq_zero] at square
  have ac : a=c := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp square).resolve_right det)).resolve_left (by norm_num))
  subst c
  have pos : 0<a*(a+1)*p^2 := mul_pos (mul_pos ha (by linarith)) (sq_pos_of_ne_zero hp)
  unfold inwardPressureCross at z
  linarith only [show a*(a+1)*p^2=0 by linear_combination z,pos]

end
end Ericksen.Plane.CylinderModes
