import Ericksen.GlobalRangeLiouville

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Phase
noncomputable section

/-- The shifted Harnack statement for the archived class of global quotient
lifts, with constant one as a consequence of Liouville rigidity. -/
theorem global_lift_shift_harnack : liftedShiftHarnack := by
  intro A ψ H C h lo hlo sym lower
  obtain ⟨s,eq⟩ := global_lift_ae_constant h hlo sym lower
  refine ⟨1,le_rfl,?_⟩
  intro c R a hr lb
  refine ⟨max (s-a) 0,le_max_right _ _,?_⟩
  filter_upwards [lb,eq] with x hx ex mem
  have lx := hx (lt_trans mem (by linarith : R/2 < R))
  change scalarLift ψ x = s at ex
  rw [ex] at lx ⊢
  rw [max_eq_left (sub_nonneg.mpr lx)]
  constructor <;> linarith

/-- For a scalar constant almost everywhere on a set of positive finite
mass, the exponential of its absolute deviation from the actual mean has
average one at every real exponent. -/
theorem constant_centered_exponential_average {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (pos : 0 < μ.real B) {v : α → ℝ} {t : ℝ}
    (eq : v =ᵐ[μ.restrict B] fun _ => t) (β : ℝ) :
    let m := (∫ p in B, v p ∂μ)/μ.real B
    IntegrableOn (fun p => Real.exp (β*|v p-m|)) B μ ∧
      (∫ p in B, Real.exp (β*|v p-m|) ∂μ)/μ.real B = 1 := by
  intro m
  have finite : μ B ≠ ⊤ := by intro h; simp [measureReal_def,h] at pos
  have mass : (∫ p in B, v p ∂μ) = μ.real B*t :=
    (integral_congr_ae eq).trans (setIntegral_const t)
  have mean : m = t := by dsimp only [m]; rw [mass]; field_simp [pos.ne']
  have one : (fun p => Real.exp (β*|v p-m|)) =ᵐ[μ.restrict B] fun _ => (1:ℝ) := by
    filter_upwards [eq] with p hp
    change v p = t at hp
    rw [hp,mean,sub_self,abs_zero,mul_zero,Real.exp_zero]
  have ci : IntegrableOn (fun _ : α => (1:ℝ)) B μ := integrableOn_const.mpr (.inr finite.lt_top)
  refine ⟨ci.congr one.symm,?_⟩
  rw [integral_congr_ae one,setIntegral_const,smul_eq_mul,mul_one,div_self pos.ne']

/-- In the global quotient class the centered exponential mean equals one
for any exponent and any real parameters of Lean’s real logarithm. In
particular it holds for all admissible local shifts and regularizations. -/
theorem lifted_log_exponential_one {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (a δ β : ℝ) (c : Space) {r : ℝ} (hr : 0 < r) :
    let u := scalarLift ψ
    let B := ellipticBall c r
    let v := fun p => Real.log (u p-a+δ)
    let m := (∫ p in B, v p)/volume.real B
    IntegrableOn (fun p => Real.exp (β*|v p-m|)) B ∧
      (∫ p in B, Real.exp (β*|v p-m|))/volume.real B = 1 := by
  obtain ⟨s,eq⟩ := global_lift_ae_constant h hlo sym lower
  have pos : 0 < volume.real (ellipticBall c r) := by
    rw [ellipticBall_volume c hr]; exact mul_pos fiveBall_unit_volume_pos (pow_pos hr _)
  apply constant_centered_exponential_average (t := Real.log (s-a+δ)) pos _ β
  filter_upwards [ae_restrict_of_ae (s := ellipticBall c r) eq] with x hx
  exact congrArg (fun z => Real.log (z-a+δ)) hx

end
end Ericksen.Plane.RadialLift
