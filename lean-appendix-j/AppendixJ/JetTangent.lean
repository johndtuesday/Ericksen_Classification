import AppendixJ.JetDeterminants
import AppendixJ.JetVariation
import AppendixJ.HeisenbergTangent

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The two equalities checked by the external arithmetic replay.
Both root signs are allowed. No choice of component enters here. -/
def identities (s u : ℝ) : Prop :=
  ∀ v w : ℂ, v^2 = (((s-1)/(u-1) : ℝ) : ℂ) - 1 → w^2 = -(((s-1)/(u-1) : ℝ) : ℂ) →
    (s*u ≠ 1 → ordinaryIdentity s u v w) ∧ (s*u = 1 → progressionIdentity s u v w)

variable {s u : ℝ} {v w : ℂ}

theorem null_squares (hi : 1 < u) :
    jointNullCenter (s : ℂ) u ![1,v,w] ↔
      v^2 = (((s-1)/(u-1) : ℝ) : ℂ) - 1 ∧ w^2 = -(((s-1)/(u-1) : ℝ) : ℂ) := by
  have e : s-1 = ((s-1)/(u-1))*(u-1) := (div_mul_cancel₀ _ (by linarith)).symm
  exact normalized_center_iff (by exact_mod_cast hi.ne') (by exact_mod_cast e) v w

theorem select_center (hi : 1 < u) (ids : identities s u) : arithmetic s u := by
  let h : ℂ := ((s-1)/(u-1) : ℝ)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (h-1) (by decide : 0 < 2)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-h) (by decide : 0 < 2)
  exact ⟨v,w,(null_squares hi).mpr ⟨hv,hw⟩,ids v w hv hw⟩

/-- Ambient tangent vectors annihilate all polynomials in the ideal.
This description makes sense for a singular or nonreduced zero set. -/
def linearSpace (I : Ideal P) (x : Fin 17 → ℂ) : Submodule ℂ (Fin 17 → ℂ) :=
  LinearMap.ker (Matrix.of (fun (p : I) (j : Fin 17) =>
    eval x (pderiv j (p : P)))).mulVecLin

theorem space_le {I : Ideal P} {d : Fin 3 → ℂ} (x : Fin 17 → ℂ)
    (necessaryRows : ∀ i, rows d i ∈ I) :
    linearSpace I x ≤ LinearMap.ker (matrixAt d x).mulVecLin := by
  intro a ha
  apply LinearMap.mem_ker.mpr
  funext i
  exact congrFun (LinearMap.mem_ker.mp ha) ⟨rows d i,necessaryRows i⟩

theorem matrix_minor (d : Fin 3 → ℂ) (x : Fin 17 → ℂ)
    (r : Fin 14 → Fin 56) (c : Fin 14 ⊕ Fin 3 ≃ Fin 17) :
    ((matrixAt d x).submatrix r (fun j => c (.inl j))).det =
      heisenbergMinor (rows d) x r c := by
  unfold heisenbergMinor jacobianBlockValue
  apply congrArg Matrix.det
  ext i j
  rfl

attribute [local irreducible] matrixAt heisenbergMinor rows

/-- The full 17-dimensional Jacobian is tested in both cases, before
discarding any of the directions complementary to the selected columns. -/
theorem kernel_bound (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (ids : identities s u) (null : jointNullCenter s u ![1,v,w]) :
    Module.finrank ℂ (LinearMap.ker
      (matrixAt (ascending s u) (heisenbergState v w)).mulVecLin) ≤ 3 := by
  obtain ⟨a,b⟩ := (null_squares hi).mp null
  obtain ⟨first,last⟩ := ids v w a b
  by_cases e : s*u = 1
  · apply heisenberg_kernel_finrank _ heisenbergProgressionRows
      (fun j => heisenbergProgressionColumns (.inl j))
    rw [matrix_minor]
    exact progression_nonzero hi (last e)
  · apply heisenberg_kernel_finrank _ heisenbergOrdinaryRows
      (fun j => heisenbergOrdinaryColumns (.inl j))
    rw [matrix_minor]
    exact ordinary_nonzero hs lo hi null e (first e)

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem frame_tangent (d : F.d = ascending s u) (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (ids : identities s u) (null : jointNullCenter s u ![1,v,w]) :
    Module.finrank ℂ (linearSpace F.relations (heisenbergState v w)) ≤ 3 :=
  (Submodule.finrank_mono (space_le _ (same_ruler _ F d))).trans (kernel_bound hs lo hi ids null)

theorem frame_bound [IsDomain A] (d : F.d = ascending s u) (full : F.full)
    (hs : 0 < s) (lo : s < 1) (hi : 1 < u) (ids : identities s u)
    (null : jointNullCenter s u ![1,v,w]) (hit : F.center v w) :
    Algebra.trdeg ℂ A ≤ 3 := by
  obtain ⟨T⟩ := ordered F d hs lo hi (select_center hi ids)
  exact F.ordered_bound full T (by exact_mod_cast hi.ne') null hit

end
end Ericksen.AppendixJ.Jet
