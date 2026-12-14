import Ericksen.EllipticBallCutoffs
import Ericksen.LowerLevelEnergy

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase Classical
open scoped ContDiff
noncomputable section

/-- Local energy on the inner ball and squared level height on the outer one.
All squared lengths in the integrands and both balls use the Euclidean metric. -/
def levelBallBound (D : Space → Space) (active : Space → Prop) (w : Space → ℝ)
    (c : Space) (r R lo coeff : ℝ) : Prop :=
  let f := fun p => if active p then pairing (D p) (D p) else 0
  IntegrableOn f (ellipticBall c r) ∧ IntegrableOn (fun p => (w p)^2) (ellipticBall c R) ∧
    lo*(∫ p in ellipticBall c r, f p) ≤ coeff/(R-r)^2 * ∫ p in ellipticBall c R, (w p)^2

private theorem ball_meas (c : Space) (R : ℝ) : MeasurableSet (ellipticBall c R) := by
  apply IsOpen.measurableSet
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

private theorem ball_level_from_test {D : Space → Space} {active : Space → Prop} {w η : Space → ℝ}
    {c : Space} {r R lo H K : ℝ} (hR : 0 < R) (hl : 0 ≤ lo) (hH : 0 ≤ H)
    (one : ∀ p ∈ ellipticBall c r, η p = 1)
    (grad : ∀ p, pairing (cartesianGradient η p) (cartesianGradient η p) ≤
      if p ∈ ellipticBall c R then K/(R-r)^2 else 0)
    (iw : LocallyIntegrable (fun p => (w p)^2))
    (energy :
      let f := fun p => if active p then η p^2 * pairing (D p) (D p) else 0
      let g := fun p => (w p)^2 * pairing (cartesianGradient η p) (cartesianGradient η p)
      Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p)) :
    levelBallBound D active w c r R lo (8*H*K) := by
  let f := fun p => if active p then η p^2 * pairing (D p) (D p) else 0
  let g := fun p => (w p)^2 * pairing (cartesianGradient η p) (cartesianGradient η p)
  change Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) at energy
  obtain ⟨hf,hg,est⟩ := energy
  let inner := ellipticBall c r
  let outer := ellipticBall c R
  have eq : EqOn f (fun p => if active p then pairing (D p) (D p) else 0) inner := by
    intro p hp
    simp [f,one p hp]
  have ib : IntegrableOn (fun p => (w p)^2) outer := by
    obtain ⟨η',dη,supp,one',_⟩ := (Classical.choose_spec elliptic_ball_cutoffs).2 c R (R+1) hR (by linarith)
    apply (locallyIntegrable_iff.mp iw _ supp).mono_set
    intro p hp
    exact subset_tsupport η' (by simp [Function.mem_support,one' p hp])
  let b := K/(R-r)^2
  have ic : Integrable (outer.indicator fun p => b*(w p)^2) :=
    (integrable_indicator_iff (ball_meas c R)).mpr (ib.const_mul b)
  have rhs : (∫ p, g p) ≤ b*(∫ p in outer, (w p)^2) := by
    rw [←integral_const_mul,←integral_indicator (ball_meas c R)]
    apply integral_mono hg ic
    intro p
    have bound := mul_le_mul_of_nonneg_left (grad p) (sq_nonneg (w p))
    by_cases mem : p ∈ outer
    · simpa [g,b,outer,mem,Set.indicator_of_mem mem,mul_comm] using bound
    · have out : p ∉ ellipticBall c R := mem
      rw [Set.indicator_of_not_mem mem]
      simpa only [if_neg out,mul_zero,g] using bound
  refine ⟨hf.integrableOn.congr_fun eq (ball_meas c r),ib,?_⟩
  rw [←setIntegral_congr_fun (ball_meas c r) eq]
  calc
    _ ≤ lo*(∫ p, f p) := mul_le_mul_of_nonneg_left (setIntegral_le_integral hf
      (Eventually.of_forall fun p => by dsimp [f]; split <;> first | exact mul_nonneg (sq_nonneg _) (pairing_nonneg _) | rfl)) hl
    _ ≤ 8*H*(∫ p, g p) := est
    _ ≤ 8*H*(b*(∫ p in outer, (w p)^2)) := mul_le_mul_of_nonneg_left rhs (by positivity)
    _ = _ := by dsimp [b,outer]; ring

/-- One absolute K works for both signs, all levels, and all translated concentric five-balls for every admitted quotient equation. Applies to any family satisfying the variational inputs. -/
theorem concentric_level_caccioppoli_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {A ψ H C}, Law A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j) →
    ∀ (k : ℝ) (c : Space) (r R : ℝ), 0 < r → r < R →
    let u := scalarLift ψ
    let D := cartesianGradient u
    levelBallBound D (fun p => k < u p) (fun p => max (u p-k) 0) c r R lo (8*H*K) ∧
    levelBallBound D (fun p => u p < k) (fun p => max (k-u p) 0) c r R lo (8*H*K) := by
  obtain ⟨K,hK,cut⟩ := elliptic_ball_cutoffs
  refine ⟨K,hK,?_⟩
  intro A ψ H C h lo hlo sym lower k c r R hr hR
  obtain ⟨η,de,comp,one,grad⟩ := cut c r R hr hR
  have ine := upper_level_square_locally_integrable_of_energy_family (Law := Law) (MeridianEnergyFamily.negate h) (-k)
  have neg (p : Space) : scalarLift (-ψ) p = -scalarLift ψ p := rfl
  simp only [neg,sub_neg_eq_add,neg_add_eq_sub] at ine
  exact ⟨ball_level_from_test (hr.trans hR) hlo.le (MeridianEnergyFamily.coeff_nonneg h) one grad (upper_level_square_locally_integrable_of_energy_family (Law := Law) h k)
    (upper_level_caccioppoli_of_energy_family (Law := Law) h hlo sym lower k de comp),
    ball_level_from_test (hr.trans hR) hlo.le (MeridianEnergyFamily.coeff_nonneg h) one grad ine (lower_level_caccioppoli_of_energy_family (Law := Law) h hlo sym lower k de comp)⟩

/-- One absolute K works for both signs, all levels, and all translated
concentric five-balls for every admitted quotient equation. -/
theorem concentric_level_caccioppoli : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {A ψ H C}, RegularWeightedEquation A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j) →
    ∀ (k : ℝ) (c : Space) (r R : ℝ), 0 < r → r < R →
    let u := scalarLift ψ
    let D := cartesianGradient u
    levelBallBound D (fun p => k < u p) (fun p => max (u p-k) 0) c r R lo (8*H*K) ∧
    levelBallBound D (fun p => u p < k) (fun p => max (k-u p) 0) c r R lo (8*H*K) :=
  @concentric_level_caccioppoli_of_energy_family RegularWeightedEquation inferInstance

end
end Ericksen.Plane.RadialLift
