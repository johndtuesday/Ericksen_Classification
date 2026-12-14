import Ericksen.RegularNetSectionReturn
import Ericksen.GermUniqueness
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Compatibility
noncomputable section

/-- Diagonal affine velocity in the volume-normalized net coordinates, with
value v at p and diagonal derivative −ℓ. -/
def netAffineTrial (p v ℓ x : V) : V := fun i => v i - ℓ i * (x i - p i)

/-- The derivative of the trial field is its constant diagonal part. -/
theorem net_affine_trial_jet (p v ℓ x : V) :
    HasFDerivAt (netAffineTrial p v ℓ)
      (ContinuousLinearMap.pi fun i => -(ℓ i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ))) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  change HasFDerivAt _ (-(ℓ i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ))) x
  exact
    (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.sub_const (p i)).const_mul (ℓ i)).const_sub (v i)

/-- Each coordinate direction is an eigenvector of the trial derivative. -/
theorem net_affine_trial_column (p v ℓ x : V) (i : Fin 3) :
    fderiv ℝ (netAffineTrial p v ℓ) x (basisVector i) = -ℓ i • basisVector i := by
  rw [(net_affine_trial_jet p v ℓ x).fderiv]
  funext j
  by_cases h : j=i
  · subst j; simp [basisVector]
  · simp [ContinuousLinearMap.pi_apply,basisVector,h,Ne.symm h]

/-- The trial field has exactly the requested initial value. -/
theorem net_affine_trial_base (p v ℓ : V) : netAffineTrial p v ℓ p=v := by
  funext i; simp [netAffineTrial]

/-- Bracketing the trial with the normalized directions measures only the
error in its three logarithmic length derivatives. -/
theorem net_affine_trial_bracket {L : Fin 3 → V → ℝ} {x : V} (reg : ∀ i,DifferentiableAt ℝ (L i) x)
    (p v ℓ : V) (A C : ℝ) (i : Fin 3) :
    let Y:=netAffineTrial p v ℓ
    let e:=normalizedNetField L A C i
    bracket e Y x = (fderiv ℝ (L i) x (Y x) - ℓ i) • e x := by
  intro Y e
  let c := (netDirectionScales A C i)⁻¹
  have jet := ((((reg i).hasFDerivAt.neg.exp).smul_const (basisVector i)).const_smul c).fderiv
  change fderiv ℝ Y x (c • Real.exp (-L i x) • basisVector i) - fderiv ℝ e x (Y x) = _
  rw [map_smul,map_smul,net_affine_trial_column]
  change _ - fderiv ℝ (fun z=>c • Real.exp (-L i z) • basisVector i) x (Y x) = _
  rw [jet]
  change _ - c • (Real.exp (-L i x) * - fderiv ℝ (L i) x (Y x)) • basisVector i =
    _ • c • Real.exp (-L i x) • basisVector i
  simp only [smul_smul,←sub_smul]
  congr 1
  ring
end
end Ericksen.OneTwist
