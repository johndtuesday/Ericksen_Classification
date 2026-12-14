import Ericksen.QuadraticPressureResidual
import Ericksen.InvertQuadraticPressures
import Ericksen.PhysicalQuadraticTensors

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- On a regular germ the two physical linear-trial pressures themselves
factor smoothly through the chosen invariant. The quadratic trials retain
their own pressure constants. -/
theorem physical_linear_pressure_profiles {c : Chart} {z : V} (hz : z ∈ c.target)
    {p : Fin 6 → V → ℝ} (bal : ∀ i, pressureBalances (elastic c (sixTrialEnergy i)) (p i) z)
    (vol : ∀ᶠ y in 𝓝 z, (spatialB c y).det = 1) (j : Fin 2)
    (H : Fin 2 → ℝ → ℝ) (D : ℝ → ℝ) :
    let I := fun (i : Fin 2) y => tracePair (spatialB c y) i
    let u := I j
    invariantGradient u z ≠ 0 → (∀ i, ContDiffAt ℝ ∞ (H i) (u z)) → ContDiffAt ℝ ∞ D (u z) →
    (∀ᶠ y in 𝓝 z, (∀ i, I i y = H i (u y)) ∧
      (spatialB c y).mulVec (invariantGradient u y) = D (u y) • invariantGradient u y) →
    ∃ P Q : ℝ → ℝ, ContDiffAt ℝ ∞ P (u z) ∧ ContDiffAt ℝ ∞ Q (u z) ∧
      ∀ᶠ y in 𝓝 z, p 0 y = P (u y) ∧ p 1 y = Q (u y) := by
  intro I u reg sh sd law
  let T := fun (i : Fin 6) => elastic c (sixTrialEnergy i)
  have su : ContDiffAt ℝ ∞ u z := (contDiffAt_pi.mp (tracePair_smooth c z hz)) j
  have st (i : Fin 6) : ∀ᶠ y in 𝓝 z, ∀ a b, ContDiffAt ℝ ∞ (fun x => T i x a b) y :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hz) fun _ hy a b => trial_stress_entries_smooth c i hy a b
  have dp := physical_principal_value_positive hz reg law.self_of_nhds.2
  let L := fun t => 2*D t
  let M := fun t => -2*(D t)⁻¹
  have eig : ∀ᶠ y in 𝓝 z, (T 0 y).mulVec (invariantGradient u y) = L (u y) • invariantGradient u y ∧
      (T 1 y).mulVec (invariantGradient u y) = M (u y) • invariantGradient u y := by
    filter_upwards [law, vol, su.continuousAt.tendsto.eventually (sd.continuousAt.eventually_ne dp.ne')] with y e v ne
    obtain ⟨pos,neg⟩ := linear_trial_tensors c y
    dsimp only [T]
    rw [pos,neg,smul_mulVec_assoc,smul_mulVec_assoc,e.2,reciprocal_principal_reading ne v e.2,smul_smul,smul_smul]
    exact ⟨rfl,rfl⟩
  have profile (a b : ℝ → ℝ) (i : Fin 6)
      (sa : ContDiffAt ℝ ∞ a (u z)) (sb : ContDiffAt ℝ ∞ b (u z))
      (e : T i =ᶠ[𝓝 z] fun y => a (u y) • T 0 y + b (u y) • T 1 y) :=
    weighted_linear_pressure_profile su reg sa sb (contDiffAt_const.mul sd : ContDiffAt ℝ ∞ L (u z))
      (contDiffAt_const.mul (sd.inv dp.ne') : ContDiffAt ℝ ∞ M (u z)) (st 0) (st 1) eig (bal 0) (bal 1)
      (smooth_pressure_of_stress (st i) (bal i)) (pressure_of_stress_germ e (bal i))
  obtain ⟨A,sa,real⟩ := profile (H 0) (fun t => -H 1 t) 2 (sh 0) (sh 1).neg (by
    filter_upwards [law] with y h
    exact (quadratic_trial_tensors c y).1.trans (by change I 0 y • _ + (-(I 1 y)) • _ = _; rw [h.1 0,h.1 1]))
  obtain ⟨B,sb,imag⟩ := profile (H 1) (H 0) 3 (sh 1) (sh 0) (by
    filter_upwards [law] with y h
    exact (quadratic_trial_tensors c y).2.trans (by change I 1 y • _ + I 0 y • _ = _; rw [h.1 0,h.1 1]))
  have unit := self_profile_unit_slope su (sh j) reg (law.mono fun _ h => h.1 j)
  apply invert_quadratic_pressure_profiles su.continuousAt (sh 0) (sh 1) sa sb
  · fin_cases j <;> simp_all
  filter_upwards [real,imag] with y re im
  exact ⟨by simpa [deriv.neg,sub_eq_add_neg] using re,im⟩

end
end Ericksen.Variable
