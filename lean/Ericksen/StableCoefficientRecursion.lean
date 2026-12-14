import Ericksen.FiniteRadialTransport
import Ericksen.StablePolynomialInverseNorm
import Ericksen.StableMajorantRadius

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

/-- Actual coefficient of R(F) − DF·V from a chart cut off strictly before degree n. -/
def radialForcing (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    (g : FormalMultilinearSeries ℝ E E) (p : FormalMultilinearSeries ℝ (stableDomain A) E) (n : ℕ) :=
  let t := chartTruncate p n
  g.comp t n - finiteTransport (stableLinearRate A) (stableQuadraticRate A Q) t n n

/-- A specified multilinear representative at every order. Only coefficients strictly below n
enter the recursion computing degree n. -/
def recursiveStableSeries (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    (g : FormalMultilinearSeries ℝ E E) (base : FormalMultilinearSeries ℝ (stableDomain A) E)
    (n : ℕ) : stableDomain A [×n]→L[ℝ] E :=
  if h : n<3 then base n else
    stablePolynomialInverse A (radialForcing A Q g
      (fun i => if hi : i<n then recursiveStableSeries A Q g base i else 0) n)
termination_by n

theorem recursiveStableSeries_low (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    (g : FormalMultilinearSeries ℝ E E) (base : FormalMultilinearSeries ℝ (stableDomain A) E)
    {n : ℕ} (h : n<3) : recursiveStableSeries A Q g base n=base n := by
  rw [recursiveStableSeries]; simp [h]

theorem recursiveStableSeries_high (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    (g : FormalMultilinearSeries ℝ E E) (base : FormalMultilinearSeries ℝ (stableDomain A) E)
    {n : ℕ} (h : 3≤n) :
    let p := recursiveStableSeries A Q g base
    p n=stablePolynomialInverse A (radialForcing A Q g p n) := by
  intro p
  have idem : chartTruncate (chartTruncate p n) n=chartTruncate p n := by funext i; by_cases hi : i<n <;> simp [chartTruncate,hi]
  change recursiveStableSeries A Q g base n=_
  rw [recursiveStableSeries,dif_neg (not_lt.mpr h)]
  change stablePolynomialInverse A (radialForcing A Q g (chartTruncate p n) n)=_
  simp only [radialForcing,idem]

theorem radialForcing_top (A : EndR) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A)
    (g : FormalMultilinearSeries ℝ E E) (p : FormalMultilinearSeries ℝ (stableDomain A) E) (k : ℕ) :
    radialForcing A Q g p (k+3)=g.comp (chartTruncate p (k+3)) (k+3)-quadraticInsertion (stableQuadraticRate A Q) (p (k+2)) := by
  simp only [radialForcing,finiteTransport_top]
  simp [nextInsertion,chartTruncate]

set_option maxHeartbeats 1600000 in
theorem recursiveStableSeries_bound [CompleteSpace E] (A : EndR)
    (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (g : FormalMultilinearSeries ℝ E E)
    (base : FormalMultilinearSeries ℝ (stableDomain A) E) (k : ℕ) :
    let p := recursiveStableSeries A Q g base
    let C := radialProjectionBound A
    let N := stableQuadraticRate A Q
    ‖p (k+3)‖ ≤ C*nonlinearMass (fun j => ‖g j‖) (fun j => ‖p j‖) (k+3) + 2*C*‖N‖*‖p (k+2)‖ := by
  intro p C N
  let M := nonlinearMass (fun j => ‖g j‖) (fun j => ‖p j‖) (k+3)
  have mpos : 0≤M := nonlinearMass_nonneg (fun i => norm_nonneg (g i)) (fun i => norm_nonneg (p i)) (k+3)
  have cpos : 0≤C := radialProjectionBound_nonneg A
  have den : 0<(k:ℝ)+1 := by positivity
  have h := stablePolynomialInverse_bound A k (radialForcing A Q g p (k+3))
  rw [←recursiveStableSeries_high A Q g base (by omega : 3≤k+3)] at h
  apply h.trans
  have f : ‖radialForcing A Q g p (k+3)‖ ≤ M+((k:ℝ)+2)*(‖p (k+2)‖*‖N‖) := by
    rw [radialForcing_top]
    apply (norm_sub_le _ _).trans
    apply add_le_add (nonlinear_comp_trunc_norm g p (by omega))
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using quadraticInsertion_norm N (p (k+2))
  change C/((k:ℝ)+1)*_≤C*M+_
  apply (mul_le_mul_of_nonneg_left f (div_nonneg cpos den.le)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ den]
  have kn := Nat.cast_nonneg (α:=ℝ) k
  nlinarith only [mul_nonneg (mul_nonneg cpos mpos) kn,
    mul_nonneg (mul_nonneg (mul_nonneg cpos (norm_nonneg N)) (norm_nonneg (p (k+2)))) kn]

theorem recursiveStableSeries_radius [CompleteSpace E] (A : EndR)
    (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A) (g : FormalMultilinearSeries ℝ E E)
    (gr : 0<g.radius) (base : FormalMultilinearSeries ℝ (stableDomain A) E) (zero : base 0=0) :
    0<FormalMultilinearSeries.radius (𝕜:=ℝ) (recursiveStableSeries A Q g base) := by
  let C := radialProjectionBound A
  have hc : 0≤C := radialProjectionBound_nonneg A
  apply normal_recurrence_radius _ g gr ((recursiveStableSeries_low A Q g base (by decide : 0<3)).trans zero)
    hc (show 0≤2*C*‖stableQuadraticRate A Q‖ by positivity)
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  exact recursiveStableSeries_bound A Q g base k
end
end Ericksen.Plane.CylinderModes
