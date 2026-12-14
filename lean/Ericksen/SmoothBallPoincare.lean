import Ericksen.BallChordAverage
import Ericksen.BallVariance

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Poincaré's inequality on translated Euclidean five-balls for a globally
C¹ scalar. The average uses product Lebesgue measure and the energy uses
the actual Cartesian gradient with Euclidean pairing. -/
theorem smooth_ball_poincare {V : Space → ℝ} (reg : ContDiff ℝ 1 V) (c : Space)
    {r : ℝ} (hr : 0 < r) :
    let B := ellipticBall c r
    let m := (∫ x in B, V x)/volume.real B
    IntegrableOn (fun x => (V x-m)^2) B ∧
      (∫ x in B, (V x-m)^2) ≤ 64*r^2*∫ x in B, pairing (cartesianGradient V x) (cartesianGradient V x) := by
  intro B m
  let e := fun x => pairing (cartesianGradient V x) (cartesianGradient V x)
  let T := 32*r^2*∫ x in B, e x
  let h := fun x y : Space => (V x - V ((1/2:ℝ) • x + (1/2:ℝ) • y))^2
  have cv := reg.continuous
  have ch : Continuous (Function.uncurry h) := by
    change Continuous (fun z : Space × Space => (V z.1-V ((1/2:ℝ) • z.1+(1/2:ℝ) • z.2))^2)
    fun_prop
  have mb : MeasurableSet B := by
    apply IsOpen.measurableSet; unfold B ellipticBall fiveLength radius; apply isOpen_lt <;> fun_prop
  have bp : 0 < volume.real B := by
    rw [show B = ellipticBall c r from rfl,ellipticBall_volume c hr]
    exact mul_pos fiveBall_unit_volume_pos (pow_pos hr _)
  have fin : volume B ≠ ⊤ := by
    intro eq
    simp [measureReal_def,eq] at bp
  have loc (f : Space → ℝ) (cf : Continuous f) : IntegrableOn f B :=
    integrableOn_ellipticBall cf.locallyIntegrable c hr
  have first := loc V reg.continuous
  have second := loc _ (reg.continuous.pow 2)
  refine ⟨(integral_centered_square fin first second m).1,?_⟩
  obtain ⟨_,_,cut⟩ := elliptic_ball_cutoffs
  obtain ⟨η,_,hc,one,_⟩ := cut c r (r+1) hr (by linarith)
  have sub : B ⊆ tsupport η := fun p hp => subset_tsupport η (by simp [Function.mem_support,one p hp])
  have prodInt : Integrable (Function.uncurry h) ((volume.restrict B).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (ch.continuousOn.integrableOn_compact (hc.prod hc)).mono_set (Set.prod_mono sub sub)
  have slice : ∀ y ∈ B, (∫ x in B, h x y) ≤ T := fun y hy => smooth_midpoint_average reg c hr hy
  have oneHalf : (∫ y in B, ∫ x in B, h x y) ≤ volume.real B*T := by
    calc
      _ ≤ ∫ _y in B, T := setIntegral_mono_on prodInt.integral_prod_right
        (integrableOn_const.mpr (Or.inr fin.lt_top)) mb slice
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  have otherHalf : (∫ y in B, ∫ x in B, h y x) ≤ volume.real B*T := by
    rw [integral_integral_swap prodInt]
    exact oneHalf
  have halves (y : Space) : (∫ x in B, (V x-V y)^2) ≤ 2*(∫ x in B, h x y)+2*(∫ x in B, h y x) := by
    have i₁ : IntegrableOn (fun x => h x y) B := loc _ (by dsimp [h]; fun_prop)
    have i₂ : IntegrableOn (fun x => h y x) B := loc _ (by dsimp [h]; fun_prop)
    have j₁ : IntegrableOn (fun x => 2*h x y) B := i₁.const_mul 2
    have j₂ : IntegrableOn (fun x => 2*h y x) B := i₂.const_mul 2
    rw [←integral_const_mul,←integral_const_mul,←integral_add j₁ j₂]
    apply setIntegral_mono_on (integral_centered_square fin first second (V y)).1 (j₁.add j₂) mb
    intro x _
    simp only [Pi.add_apply,h]; rw [add_comm ((1/2:ℝ) • y) ((1/2:ℝ) • x)]
    nlinarith only [sq_nonneg (V x + V y - 2 * V ((1/2:ℝ) • x+(1/2:ℝ) • y))]
  have expansion (y : Space) := (integral_centered_square fin first second (V y)).2
  have pairInt : IntegrableOn (fun y => ∫ x in B, (V x-V y)^2) B := by
    have identity : (fun y => ∫ x in B, (V x-V y)^2) = _ := funext expansion
    rw [identity]
    exact loc _ (((continuous_const.sub ((continuous_const.mul cv).mul continuous_const)).add
      (continuous_const.mul (cv.pow 2))))
  have j₁ : IntegrableOn (fun y => 2*(∫ x in B, h x y)) B := prodInt.integral_prod_right.const_mul 2
  have j₂ : IntegrableOn (fun y => 2*(∫ x in B, h y x)) B := prodInt.integral_prod_left.const_mul 2
  have doubled : (∫ y in B, ∫ x in B, (V x-V y)^2) ≤
      ∫ y in B, 2*(∫ x in B, h x y)+2*(∫ x in B, h y x) :=
    integral_mono (μ := volume.restrict B) (f := fun y => ∫ x in B, (V x-V y)^2)
      (g := fun y => 2*(∫ x in B, h x y)+2*(∫ x in B, h y x)) pairInt (j₁.add j₂) halves
  rw [integral_add j₁ j₂,
    integral_const_mul,integral_const_mul,pairwise_square_variance fin bp first second] at doubled
  apply (mul_le_mul_left (show 0 < 2*volume.real B by positivity)).mp
  change 2*volume.real B*(∫ x in B, (V x-m)^2) ≤ _ at doubled
  calc
    _ ≤ 2*(∫ y in B, ∫ x in B, h x y)+2*(∫ y in B, ∫ x in B, h y x) := doubled
    _ ≤ 2*(volume.real B*T)+2*(volume.real B*T) := add_le_add (mul_le_mul_of_nonneg_left oneHalf (by norm_num)) (mul_le_mul_of_nonneg_left otherHalf (by norm_num))
    _ = _ := by dsimp only [T,e]; ring

end
end Ericksen.Plane.RadialLift
