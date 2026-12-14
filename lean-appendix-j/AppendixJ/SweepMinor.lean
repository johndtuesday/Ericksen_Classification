import AppendixJ.SweepProgression
import AppendixJ.BalanceMinors

namespace Ericksen.AppendixJ.Sweep
open Jet Balance
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
set_option maxRecDepth 8000
attribute [local irreducible] matrixAt rows heisenbergMinor matrixOff matrixOn

/-- The two-variable factorization, retained for comparison with
the full arithmetic replay. -/
def OffFormula : Prop :=
  ∀ h u : ℝ, let s := 1+h*(u-1)
    (matrixOff h u).det*(u-1)^12 =
      -8053063680*h^12*u^6*(h-1)^17*s^6*(h*u+1)*poly s u

theorem determinants (off : OffFormula) : Determinants := ⟨off,progression⟩

/-- For incidence, a single compatible pair of roots suffices.
Only the indicated branch of the comparison is used. -/
def OneCenter (s u : ℝ) :=
  ∃ v w : ℂ, jointNullCenter (s : ℂ) u ![1,v,w] ∧ Jacobian s u v w

def OffAt (s u : ℝ) := s*u ≠ 1 → (matrixOff ((s-1)/(u-1)) u).det ≠ 0

variable {s u : ℝ} {v w : ℂ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (null : jointNullCenter (s : ℂ) u ![1,v,w]) (cmp : Jacobian s u v w)

include hi in
theorem one_center (h : Comparisons s u) : OneCenter s u := by
  let k : ℂ := ((s-1)/(u-1) : ℝ)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (k-1) (by decide : 0 < 2)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-k) (by decide : 0 < 2)
  exact ⟨v,w,(null_squares hi).mpr ⟨hv,hw⟩,h v w hv hw⟩

include hs lo hi null cmp

/-- Transport from the cleared progression determinant to the actual
Jacobian. Only the entry equalities for this branch are needed. -/
theorem on_identity (on : s*u = 1) : progressionIdentity s u v w := by
  obtain ⟨hv,hw⟩ := root_units hs lo hi null
  have t := transport_det (cmp.on on)
  rw [scale_on,cols_on,rows_on] at t
  have z := remove_on hv hw t
  have h : 0 < u := by linarith
  simpa only [one_mul] using denormalize (r:=1) (by positivity)
    (z.trans (one_mul _).symm) (on_factor u (progression u))

theorem on_nonzero (on : s*u = 1) : Jet.progression s u v w ≠ 0 :=
  progression_nonzero hi (on_identity hs lo hi null cmp on)

theorem off_nonzero (test : OffAt s u) (off : s*u ≠ 1) :
    Jet.ordinary s u v w ≠ 0 := by
  obtain ⟨hv,hw⟩ := root_units hs lo hi null
  have t := transport_det (cmp.off off)
  rw [rows_off] at t
  have k := mul_ne_zero (mul_ne_zero (pow_ne_zero 7 hv) (pow_ne_zero 6 hw))
    (show ((matrixOff ((s-1)/(u-1)) u).det : ℂ) ≠ 0 by exact_mod_cast test off)
  exact right_ne_zero_of_mul (right_ne_zero_of_mul (t.symm ▸ k))

theorem kernel (test : OffAt s u) :
    Module.finrank ℂ (LinearMap.ker
      (matrixAt (ascending s u) (heisenbergState v w)).mulVecLin) ≤ 3 := by
  by_cases e : s*u = 1
  · apply heisenberg_kernel_finrank _ heisenbergProgressionRows
      (fun j => heisenbergProgressionColumns (.inl j))
    rw [matrix_minor]
    exact on_nonzero hs lo hi null cmp e
  · apply heisenberg_kernel_finrank _ heisenbergOrdinaryRows
      (fun j => heisenbergOrdinaryColumns (.inl j))
    rw [matrix_minor]
    exact off_nonzero hs lo hi null cmp test e

omit null cmp in
theorem witness {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
    (d : F.d = ascending s u) (test : OffAt s u) (matchJ : OneCenter s u) :
    Nonempty (OrderedMinor F s u) := by
  obtain ⟨v,w,z,c⟩ := matchJ
  exact ⟨⟨v,w,z,rows (ascending s u),
    off_nonzero hs lo hi z c test,on_nonzero hs lo hi z c,
    fun G e _ => ⟨fun _ _ => same_ruler _ G (e.trans d) _,
      fun _ _ => same_ruler _ G (e.trans d) _⟩⟩⟩

omit null cmp in
theorem off_of_formula (h : OffFormula) : OffAt s u := by
  intro off
  obtain ⟨neg,ne,_,_,eq,equiv,hx⟩ := heisenberg_chamber hs lo hi
  have e := h ((s-1)/(u-1)) u
  dsimp only at e
  rw [eq] at e
  have hp : poly s u ≠ 0 := by
    rw [chamber_eq s u hs.ne']
    exact mul_ne_zero (pow_ne_zero _ hs.ne') (chamber_pos hx (sub_pos.mpr hi)).ne'
  apply left_ne_zero_of_mul (b := (u-1)^12)
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ neg.ne)) (pow_ne_zero _ (zero_lt_one.trans hi).ne'))
      (pow_ne_zero _ ne)) (pow_ne_zero _ hs.ne')) (mt equiv.mp off)) hp

end
end Ericksen.AppendixJ.Sweep
