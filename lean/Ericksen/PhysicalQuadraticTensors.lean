import Ericksen.ProfileStressDivergence

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The original stresses of the two linear trials include the factor two
and the negative sign on the inverse strain. -/
theorem linear_trial_tensors (c : Chart) (y : V) :
    elastic c (sixTrialEnergy 0) y = (2:ℝ) • spatialB c y ∧
    elastic c (sixTrialEnergy 1) y = (-2:ℝ) • (spatialB c y).adjugate := by
  constructor <;> simp [six_physical_trial_stress,sixTrialWeights,neg_smul]

/-- The measured quadratic stresses are the two different linear
combinations of the linear trial tensors at the same physical point. -/
theorem quadratic_trial_tensors (c : Chart) (y : V) :
    let s := tracePair (spatialB c y) 0
    let t := tracePair (spatialB c y) 1
    let T := elastic c (sixTrialEnergy 0) y
    let S := elastic c (sixTrialEnergy 1) y
    elastic c (sixTrialEnergy 2) y = s • T + (-t) • S ∧
    elastic c (sixTrialEnergy 3) y = t • T + s • S := by
  dsimp only
  constructor <;> ext i j <;> simp [six_physical_trial_stress,sixTrialWeights,Matrix.sub_apply] <;> ring

/-- Each of the six measured stresses has smooth Cartesian entries at
every point of the physical target. -/
theorem trial_stress_entries_smooth (c : Chart) (i : Fin 6) {y : V} (hy : y ∈ c.target) (j k : Fin 3) :
    ContDiffAt ℝ ∞ (fun x => elastic c (sixTrialEnergy i) x j k) y := by
  have I := tracePair_smooth c y hy
  have dd (a : Fin 2) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (sixTrialEnergy i) (tracePair (spatialB c x)) (basisVector a)) y :=
    ((((six_trial_smooth i).contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := basisVector a)))).comp y I
  have sa := strain_entries_smooth c y hy j k
  exact ((contDiffAt_const.mul (dd 0)).mul sa.1).sub ((contDiffAt_const.mul (dd 1)).mul sa.2)

/-- A local identity of stress tensors preserves the very same pressure. -/
theorem pressure_of_stress_germ {T S : V → Mat} {p : V → ℝ} {z : V}
    (eq : T =ᶠ[𝓝 z] S) (bal : pressureBalances T p z) : pressureBalances S p z := by
  filter_upwards [eventually_eventually_nhds.mpr eq, bal] with y near law
  exact ⟨law.1,fun i => (congrFun (germ_divergence_equal T S near).symm i).trans (law.2 i)⟩

/-- Cartesian row divergence commutes with multiplication by a constant
at every point where the original entries are differentiable. -/
theorem constant_stress_force {T : V → Mat} {x : V} (a : ℝ)
    (dt : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) :
    divergence (fun y => a • T y) x = a • divergence T x := by
  ext i
  change (∑ j, fderiv ℝ (fun y => a * T y i j) x (basisVector j)) = a * _
  unfold divergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_const_mul (dt i j)]; rfl

end
end Ericksen.Variable
