import Ericksen.BallPoincareSegments

namespace Ericksen.Plane.RadialLift
open Set MeasureTheory
noncomputable section

/-- Expansion of the second moment about an arbitrary constant, on a set
of finite measure. Both first and second moments are assumed integrable. -/
theorem integral_centered_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (finite : μ B ≠ ⊤) {V : α → ℝ}
    (first : IntegrableOn V B μ) (second : IntegrableOn (fun x => V x^2) B μ) (a : ℝ) :
    IntegrableOn (fun x => (V x-a)^2) B μ ∧
      (∫ x in B, (V x-a)^2 ∂μ) =
        (∫ x in B, V x^2 ∂μ) - (2*a)*(∫ x in B, V x ∂μ) + μ.real B*a^2 := by
  have h : (fun x => (V x-a)^2) = fun x => V x^2-(2*a)*V x+a^2 := by funext x; ring
  have i : IntegrableOn (fun _ : α => a^2) B μ := integrableOn_const.mpr (Or.inr finite.lt_top)
  rw [h]
  refine ⟨(second.sub (first.const_mul _)).add i,?_⟩
  have mul : IntegrableOn (fun x => (2*a)*V x) B μ := first.const_mul _
  have diff : IntegrableOn (fun x => V x^2-(2*a)*V x) B μ := second.sub mul
  rw [integral_add diff i,integral_sub second mul,
    integral_const_mul,setIntegral_const,smul_eq_mul]

/-- Pairwise squared differences integrate to twice the mass times the
squared deviation about the actual average, with no symmetry or regularity
assumption on the set or on the function. -/
theorem pairwise_square_variance {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (finite : μ B ≠ ⊤) (pos : 0 < μ.real B) {V : α → ℝ}
    (first : IntegrableOn V B μ) (second : IntegrableOn (fun x => V x^2) B μ) :
    let m := (∫ x in B, V x ∂μ)/μ.real B
    (∫ y in B, ∫ x in B, (V x-V y)^2 ∂μ ∂μ) =
      2*μ.real B*(∫ x in B, (V x-m)^2 ∂μ) := by
  intro m
  let s := ∫ x in B, V x ∂μ
  let q := ∫ x in B, V x^2 ∂μ
  let b := μ.real B
  have ex (y : α) := (integral_centered_square finite first second (V y)).2
  have eq (y : α) : (∫ x in B, (V x-V y)^2 ∂μ) = q - (2*s)*V y + b*(V y)^2 := by
    rw [ex]; dsimp only [q,s,b]; ring
  simp_rw [eq]
  have con : IntegrableOn (fun _ : α => q) B μ := integrableOn_const.mpr (Or.inr finite.lt_top)
  have mul : IntegrableOn (fun x => (2*s)*V x) B μ := first.const_mul _
  have diff : IntegrableOn (fun x => q-(2*s)*V x) B μ := con.sub mul
  rw [integral_add diff (second.const_mul b),
    integral_sub con mul,integral_const_mul,integral_const_mul,setIntegral_const,
    smul_eq_mul,(integral_centered_square finite first second m).2]
  change b*q - 2*s*s + b*q = 2*b*(q-2*(s/b)*s+b*(s/b)^2)
  field_simp [show b ≠ 0 from pos.ne']
  ring

end
end Ericksen.Plane.RadialLift
