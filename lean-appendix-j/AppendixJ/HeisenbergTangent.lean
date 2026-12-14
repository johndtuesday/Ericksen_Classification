import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- A fourteen-row certificate bounds the full ambient *seventeen-coordinate*
kernel, with every perturbation slot still present. The determinant value and
the identification of the rows with Jacobian equations are external inputs. -/
theorem heisenberg_kernel_finrank {m : ℕ} (A : Matrix (Fin m) (Fin 17) ℂ)
    (rows : Fin 14 → Fin m) (cols : Fin 14 → Fin 17)
    (minor : (A.submatrix rows cols).det ≠ 0) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ 3 := by
  have mono := Cardinal.toNat_le_toNat (A.cRank_submatrix_le rows cols)
    (lt_of_le_of_lt A.cRank_le_card_width (by simpa using Cardinal.nat_lt_aleph0 17))
  rw [Matrix.cRank_toNat_eq_rank, Matrix.cRank_toNat_eq_rank,
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr minor))] at mono
  have count := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at count
  simp only [Module.finrank_pi, Fintype.card_fin] at count mono
  omega

/-- J.1.9. Off the spectral progression use the first witness. On it use the
second. Every genuine Zariski tangent vector must satisfy all necessary rows. -/
theorem heisenberg_tangent_finrank {m : ℕ} (A : Matrix (Fin m) (Fin 17) ℂ)
    (T : Submodule ℂ (Fin 17 → ℂ)) (tangent : T ≤ LinearMap.ker A.mulVecLin)
    (s u : ℝ) (row₁ row₂ : Fin 14 → Fin m) (col₁ col₂ : Fin 14 → Fin 17)
    (off : s*u ≠ 1 → (A.submatrix row₁ col₁).det ≠ 0)
    (onProgression : s*u = 1 → (A.submatrix row₂ col₂).det ≠ 0) :
    Module.finrank ℂ T ≤ 3 := by
  apply (Submodule.finrank_mono tangent).trans
  by_cases prog : s*u = 1
  · exact heisenberg_kernel_finrank A row₂ col₂ (onProgression prog)
  · exact heisenberg_kernel_finrank A row₁ col₁ (off prog)

end Ericksen.AppendixJ
