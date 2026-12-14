import Ericksen.LevelCaccioppoli

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Negation of the phase preserves the same coefficient field, weighted
equilibrium and gradient bound on the punctured half-plane. -/
theorem RegularWeightedEquation.neg {A ψ H C} (h : RegularWeightedEquation A ψ H C) :
    RegularWeightedEquation A (-ψ) H C :=
  MeridianEnergyFamily.negate h

private theorem lifted_negative_gradient (ψ : P → ℝ) (p : Space) :
    cartesianGradient (scalarLift (-ψ)) p = -cartesianGradient (scalarLift ψ) p := by
  apply Prod.ext
  · funext i
    exact deriv.neg
  · exact deriv.neg

/-- Lower-level Caccioppoli inequality on the whole Cartesian lift. Applies to any family satisfying the variational inputs. -/
theorem lower_level_caccioppoli_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (k : ℝ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    let f := fun p => if u p < k then η p^2 * pairing (D p) (D p) else 0
    let g := fun p => (max (k-u p) 0)^2 * pairing (G p) (G p)
    Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) := by
  have eq (p : Space) : scalarLift (-ψ) p = -scalarLift ψ p := rfl
  have nn (v : Space) : pairing (-v) (-v) = pairing v v := by simp [pairing]
  simpa only [lifted_negative_gradient,nn,eq,neg_lt_neg_iff,sub_neg_eq_add,neg_add_eq_sub]
    using upper_level_caccioppoli_of_energy_family (Law := Law) (MeridianEnergyFamily.negate h) hlo sym lower (-k) reg comp

/-- Lower-level Caccioppoli inequality on the whole Cartesian lift. -/
theorem lower_level_caccioppoli {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (k : ℝ) {η : Space → ℝ} (reg : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let u := scalarLift ψ
    let D := cartesianGradient u
    let G := cartesianGradient η
    let f := fun p => if u p < k then η p^2 * pairing (D p) (D p) else 0
    let g := fun p => (max (k-u p) 0)^2 * pairing (G p) (G p)
    Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) :=
  @lower_level_caccioppoli_of_energy_family RegularWeightedEquation inferInstance A ψ H C h lo hlo sym lower k η reg comp

end
end Ericksen.Plane.RadialLift
