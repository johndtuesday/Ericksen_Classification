import Ericksen.NullInverseFrame
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Transport a diagonal leaf endomorphism to its covariant components
using the actual inverse columns, for arbitrary principal eigenvalues. -/
def nullDiagonalReading (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (m n : ℝ) (i j : Fin 3) (y : V) :=
  let o:=K.symm y
  let H:=fun k=>nullInverseColumn K k y
  m*poleLeafWeight L t 0 o*H i 0*H j 0+n*poleLeafWeight L t 2 o*H i 2*H j 2

/-- At the simple middle pole the metric derivative is diagonal in the
material axes, with fixed raised eigenvalues minus the reciprocal gaps. -/
def nullPencilVariation (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V) :=
  nullDiagonalReading L t K (-(t 0)⁻¹) (-(t 2)⁻¹)

/-- The tangential metric of the shifted inverse pencil, expressed in
the chosen developing chart at zero shift. The chart is held fixed
as the pencil parameter changes. -/
def nullPencilMetric (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (i j : Fin 3) (y : V) (ε : ℝ) :=
  let H:=fun k=>nullInverseColumn K k y
  (netLapse L 0 (K.symm y))^2/(t 0+ε)*H i 0*H j 0+
    (netLapse L 2 (K.symm y))^2/(t 2+ε)*H i 2*H j 2

/-- Every developed component of M is the ordinary parameter derivative
of its measured pencil metric at zero, with no condition on orientation. -/
theorem null_pencil_metric_derivative (L : Fin 3 → V → ℝ) {t : V} (K : PartialHomeomorph V V)
    (n₀ : t 0≠0) (n₂ : t 2≠0) (i j : Fin 3) (y : V) :
    HasDerivAt (nullPencilMetric L t K i j y) (nullPencilVariation L t K i j y) 0 := by
  have d (a b c : ℝ) {s : ℝ} (nz : s≠0) :
      HasDerivAt (fun r=>a/(s+r)*b*c) (-s⁻¹*(a/s)*b*c) 0 := by
    have hs : s+0≠0 := by simpa
    apply ((((hasDerivAt_const 0 a).div ((hasDerivAt_id' (0:ℝ)).const_add s) hs).mul_const b).mul_const c).congr_deriv
    simp;ring
  apply HasDerivAt.add (d _ _ _ n₀) (d _ _ _ n₂)

/-- The two null basis vectors and their unit mixed pairing force each
diagonal principal line to contribute one half to the mixed metric.
For simultaneous diagonal readings this determines the spectral gap
product and the scalar commutation identity without dividing by a shape entry. -/
theorem null_binary_spectral_readings {a b r s u v : ℝ}
    (xx : a*r^2+b*s^2=0) (zz : a*u^2+b*v^2=0) (xz : a*r*u+b*s*v=1)
    (m n h k : ℝ) :
    m*a*r*u+n*b*s*v=(m+n)/2 ∧
    (m*a*r^2+n*b*s^2)*(m*a*u^2+n*b*v^2)=(m-n)^2/4 ∧
    (m*a*r^2+n*b*s^2)*(h*a*u^2+k*b*v^2)=(m*a*u^2+n*b*v^2)*(h*a*r^2+k*b*s^2) := by
  have square : (a*r*u)^2=(b*s*v)^2 := by linear_combination (a*u^2)*xx-(b*s^2)*zz
  have eq : a*r*u=b*s*v := by
    have prod : (a*r*u-b*s*v)*(a*r*u+b*s*v)=0 := by linear_combination square
    rw [xz,mul_one] at prod;linarith
  have half : a*r*u=1/2 := by linarith
  have row (g j : ℝ) : g*a*r^2+j*b*s^2=(g-j)*(a*r^2) := by linear_combination j*xx
  have col (g j : ℝ) : g*a*u^2+j*b*v^2=(g-j)*(a*u^2) := by linear_combination j*zz
  refine ⟨by linear_combination (m+n)/2*xz+(m-n)/2*eq,?_,?_⟩
  · rw [row,col];calc
      _ = (m-n)^2*(a*r*u)^2 := by ring
      _ = _ := by rw [half];ring
  · rw [row,col,col,row];ring

/-- The fixed physical simple spectrum makes the measured pencil gap
strictly positive and the vertical component of M nonzero. All three
spectral relations hold for the physical shape on an entire image neighborhood. -/
theorem null_developed_spectral_rows {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (chart : isMovingMiddlePoleChart L t p Z K) (distinct : -(t 0)⁻¹≠ -(t 2)⁻¹) :
    let m:= -(t 0)⁻¹;let n:= -(t 2)⁻¹
    let M:=nullPencilVariation L t K;let B:=developedNullShape L t K
    0<(m-n)^2/4 ∧ ∀ᶠ y in 𝓝 (K p),M 1 2 y=(m+n)/2 ∧ M 2 2 y≠0 ∧
      M 1 1 y*M 2 2 y=(m-n)^2/4 ∧ M 1 1 y*B 2 2 y=M 2 2 y*B 1 1 y ∧
      (M 2 2 y)^2*B 1 1 y=(m-n)^2/4*B 2 2 y := by
  intro m n M B
  have pos : 0<(m-n)^2/4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr distinct)) (by norm_num)
  refine ⟨pos,?_⟩
  filter_upwards [null_inverse_pairings chart] with y pair
  let H := fun i=>nullInverseColumn K i y
  let a:=poleLeafWeight L t 0 (K.symm y)
  let b:=poleLeafWeight L t 2 (K.symm y)
  have xx : a*(H 1 0)^2+b*(H 1 2)^2=0 := by simpa [a,b,H,basisVector,pow_two,mul_assoc] using pair.2 1 1 (by decide) (by decide)
  have zz : a*(H 2 0)^2+b*(H 2 2)^2=0 := by simpa [a,b,H,basisVector,pow_two,mul_assoc] using pair.2 2 2 (by decide) (by decide)
  have xz : a*H 1 0*H 2 0+b*H 1 2*H 2 2=1 := by simpa [a,b,H,basisVector] using pair.2 1 2 (by decide) (by decide)
  have eq:=null_binary_spectral_readings xx zz xz m n (netShapeRate L 1 0 (K.symm y)) (netShapeRate L 1 2 (K.symm y))
  have mixed : M 1 2 y=(m+n)/2 := eq.1
  have prod : M 1 1 y*M 2 2 y=(m-n)^2/4 := by simpa [M,nullPencilVariation,nullDiagonalReading,a,b,H,m,n,pow_two,mul_assoc] using eq.2.1
  have comm : M 1 1 y*B 2 2 y=M 2 2 y*B 1 1 y := by
    simpa [M,B,nullPencilVariation,nullDiagonalReading,developedNullShape,a,b,H,nullInverseColumn,poleLeafWeight,
      m,n,pow_two,div_eq_mul_inv,mul_assoc] using eq.2.2
  refine ⟨mixed,fun h=>by rw [h,mul_zero] at prod;exact pos.ne prod,prod,comm,?_⟩
  rw [←prod];linear_combination -M 2 2 y*comm

end
end Ericksen.OneTwist
