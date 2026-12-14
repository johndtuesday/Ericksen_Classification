import Ericksen.MeridianCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian

/-- Principal components of the two signed unit coordinate directions. -/
def meridianComponents (G ω : ℝ) (b : Fin 2) (z : Vec 17 × V) : V :=
  let o := principalSpinVector z.1 z.2
  if b = 0 then (-G⁻¹) • crossProduct o z.2 else ω⁻¹ • o

/-- The first bracket block scales linearly, so it cancels the reciprocal
factor of the generator in a lifted velocity component. -/
theorem normalized_bracket_contraction (r : ℝ) (hr : r ≠ 0) (S : Vec 17) (u : V) (i k : Fin 3) :
    (∑ a, (u a / r) * coeff (brackets (dilation r S)) a i k) = ∑ a,u a * coeff (brackets S) a i k := by
  rw [(block_dilation r S).1]
  apply Finset.sum_congr rfl
  intro a _
  have h : coeff (r • brackets S) a i k = r * coeff (brackets S) a i k := by
    fin_cases a <;> fin_cases i <;> simp [Frame.coeff]
  rw [h]; field_simp; ring

/-- The determining fields scale at a measured based state by weight plus one. -/
theorem based_determining_dilation {d : V} (g : BasedFrame d) (pos : ∀ i,0 < d i)
    (inj : Function.Injective d) (r : ℝ) (i : Fin 3) (j : Fin 17) :
    determining d i (dilation r g.state) j = r^(weight j + 1) * determining d i g.state j := by
  obtain ⟨_,atMark,_,_,system⟩ := g.system pos inj
  exact determining_scale system atMark r i j

/-- Smoothness of the normalized reading at a positive-radius mark is
inherited from the state and velocity of the unscaled section. -/
theorem normalized_reading_contDiffAt (S : P → Vec 17) (u : P → V) (y : P) (hy : 0 < y 0)
    (hs : ContDiffAt ℝ 2 S y) (hu : ContDiffAt ℝ 2 u y) :
    ContDiffAt ℝ 2 (realAugmentedPoint ∘ rotationReading S u) y := by
  apply contDiffAt_pi.mpr
  intro n; cases n with
  | inl j => exact ((contDiff_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2)).contDiffAt.pow _).mul (contDiffAt_pi.mp hs j)
  | inr k => exact (contDiffAt_pi.mp hu k).div (contDiff_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2)).contDiffAt hy.ne'

/-- Cartesian derivative of the twenty normalized readings in either meridian direction. -/
theorem normalized_meridian_derivative (S : P → Vec 17) (u : P → V) (b : Fin 2) (y : P)
    (hy : 0 < y 0) (hs : DifferentiableAt ℝ S y) (hu : DifferentiableAt ℝ u y) :
    let θ : ℝ := if b = 0 then 1 else 0
    let z := rotationReading S u y
    fderiv ℝ (realAugmentedPoint ∘ rotationReading S u) y (meridianInputField b y) =
      Sum.elim (fun j => (y 0)^(weight j+1) * fderiv ℝ S y (chartBasis b) j + θ * weight j * z.1 j)
        (fun k => fderiv ℝ u y (chartBasis b) k - θ * z.2 k) := by
  intro θ z
  let F := realAugmentedPoint ∘ rotationReading S u
  have hr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := y)
  have dF : DifferentiableAt ℝ F y := by
    apply differentiableAt_pi.mpr; intro n; cases n with
    | inl j => exact (hr.differentiableAt.pow _).mul (differentiableAt_pi.mp hs j)
    | inr k =>
      change DifferentiableAt ℝ (fun x : P => u x k / x 0) y
      simpa only [div_eq_mul_inv] using (differentiableAt_pi.mp hu k).mul (hr.differentiableAt.inv hy.ne')
  let T := meridianTimePath b y
  have base : T 0 = y := meridian_time_path_base b y
  have path : HasDerivAt T (meridianInputField b y) 0 := base ▸ meridian_time_path_derivative b y 0
  have rad : HasDerivAt (fun t => T t 0) (θ * T 0 0) 0 := by
    have dp := hasDerivAt_pi.mp path 0
    convert dp using 1
    rw [base]; fin_cases b <;> simp [θ,meridianInputField,Pi.basisFun_apply]
  have state := (base ▸ hs : DifferentiableAt ℝ S (T 0)).hasFDerivAt.comp_hasDerivAt 0 path
  have vel := (base ▸ hu : DifferentiableAt ℝ u (T 0)).hasFDerivAt.comp_hasDerivAt 0 path
  have packed := (base ▸ dF : DifferentiableAt ℝ F (T 0)).hasFDerivAt.comp_hasDerivAt 0 path
  have h := packed.unique (normalized_curve_derivative (S ∘ T) (u ∘ T) (fun t => T t 0) 0 θ _ _
    (by simpa only [base] using hy.ne') rad state vel)
  rw [base] at h
  change fderiv ℝ F y (meridianInputField b y) = _
  rw [h]
  ext n; cases n with
  | inl j =>
    simp only [Function.comp_apply,base,Sum.elim_inl,show meridianInputField b y=y 0 • chartBasis b from rfl,
      map_smul,Pi.smul_apply,smul_eq_mul,pow_succ,z,rotationReading]
    ring
  | inr k =>
    simp only [Function.comp_apply,base,Sum.elim_inr,show meridianInputField b y=y 0 • chartBasis b from rfl,
      map_smul,Pi.smul_apply,smul_eq_mul,z,rotationReading]
    field_simp

/-- Evaluate either normalized field uniformly. The radial field alone has
the Euler summand, with opposite signs in the state and velocity slots. -/
theorem meridian_polynomial_slots (d : V) (G ω : ℝ) (b : Fin 2) (z : Vec 17 × V) (n : AugmentedIndex) :
    polynomialVelocity (if b = 0 then normalizedRadialPoly d G else normalizedAxialPoly d ω) (realAugmentedPoint z) n =
      (∑ i,meridianComponents G ω b z i * MvPolynomial.eval (realAugmentedPoint z) (liftedFramePoly d i n)) +
        (if b = 0 then 1 else 0 : ℝ) * Sum.elim (fun j => (weight j : ℝ) * z.1 j) (fun k => -z.2 k) n := by
  rcases z with ⟨S,u⟩
  fin_cases b <;> simp [realAugmentedPoint,meridianComponents,normalized_radial_evaluation,normalized_axial_evaluation]

/-- At each positive mark, the two unscaled coordinate jets and the based
frame's determining law give the derivative of the actual normalized map. -/
theorem normalized_meridian_jets (d : V) (g : P → BasedFrame d) (u : P → V) (G ω : ℝ) (b : Fin 2) (y : P)
    (hy : 0 < y 0) (pos : ∀ i,0 < d i) (inj : Function.Injective d) :
    let S := fun a => (g a).state
    let z := rotationReading S u y
    let v := meridianComponents G ω b z
    DifferentiableAt ℝ S y → DifferentiableAt ℝ u y →
    (∀ j, fderiv ℝ S y (chartBasis b) j = ∑ i,v i * determining d i (S y) j) →
    (∀ k, fderiv ℝ u y (chartBasis b) k = ∑ i,v i * ∑ a,u y a * coeff (brackets (S y)) a i k) →
    fderiv ℝ (realAugmentedPoint ∘ rotationReading S u) y (meridianInputField b y) =
      polynomialVelocity (if b = 0 then normalizedRadialPoly d G else normalizedAxialPoly d ω) (realAugmentedPoint z) := by
  intro S z v hs hu ds du
  rw [normalized_meridian_derivative S u b y hy hs hu]
  ext n
  rw [meridian_polynomial_slots]
  cases n with
  | inl j =>
    simp only [Sum.elim_inl,ds,realAugmentedPoint,lifted_frame_poly_state]
    change _ = (∑ i,v i * determining d i (dilation (y 0) (g y).state) j) + _
    simp_rw [based_determining_dilation (g y) pos inj]
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · ring
  | inr k =>
    simp only [Sum.elim_inr,du,realAugmentedPoint,lifted_frame_poly_velocity]
    simp_rw [show ∀ i,(∑ a,z.2 a * coeff (brackets z.1) a i k) = ∑ a,u y a * coeff (brackets (S y)) a i k
      from fun i => normalized_bracket_contraction (y 0) hy.ne' (S y) (u y) i k]
    change _ = (∑ i,v i * ∑ a,u y a * coeff (brackets (S y)) a i k) + _
    ring

end
end Ericksen.Plane
