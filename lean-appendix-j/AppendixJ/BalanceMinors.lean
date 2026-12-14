import AppendixJ.BalanceDet
import AppendixJ.BalanceCancelRoots
import AppendixJ.BalanceMatrixOn
import AppendixJ.BalanceMatrixOff

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

open Jet
attribute [local irreducible] matrixAt rows heisenbergMinor matrixOff matrixOn

/-- Two polynomial identities with no roots, signs, or denominators.
They are still required inputs. In the first formula s = 1+h(u-1).
The second formula has only one indeterminate. -/
structure Determinants : Prop where
  off : ∀ h u : ℝ, let s := 1+h*(u-1)
    (matrixOff h u).det*(u-1)^12 =
      -8053063680*h^12*u^6*(h-1)^17*s^6*(h*u+1)*poly s u
  on : ∀ u : ℝ, (matrixOn u).det = -103079215104*u^12*(u+1)^16*shifted (u-1)

/-- Only the entries of the relevant minor are compared. In particular
the specialized matrix is used solely on the geometric progression. -/
structure Jacobian (s u : ℝ) (v w : ℂ) : Prop where
  off : s*u ≠ 1 → Entries s u v w heisenbergOrdinaryRows heisenbergOrdinaryColumns
    (rowOffSign v w) (colOffSign v w) (offScale s ((s-1)/(u-1)) u) (matrixOff ((s-1)/(u-1)) u)
  on : s*u = 1 → Entries s u v w heisenbergProgressionRows heisenbergProgressionColumns
    (rowOnSign v w) (colOnSign v w) (onScale u) (matrixOn u)

def Comparisons (s u : ℝ) : Prop :=
  ∀ v w : ℂ, v^2 = (((s-1)/(u-1) : ℝ) : ℂ) - 1 → w^2 = -(((s-1)/(u-1) : ℝ) : ℂ) →
    Jacobian s u v w

variable {s u : ℝ} {v w : ℂ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
    (p : Determinants) (matchJ : Jacobian s u v w)
    (null : jointNullCenter (s : ℂ) u ![1,v,w])
include hs lo hi p matchJ null

theorem off_identity (off : s*u ≠ 1) : ordinaryIdentity s u v w := by
  obtain ⟨hv,hw⟩ := root_units hs lo hi null
  have ew := ((null_squares hi).mp null).2
  obtain ⟨hn,hm,hu,_,eq,_⟩ := heisenberg_chamber hs lo hi
  have t := transport_det (matchJ.off off)
  rw [scale_off,cols_off,rows_off] at t
  have z := remove_off hv hw ew t
  have q := p.off ((s-1)/(u-1)) u
  dsimp only at q
  rw [eq] at q
  exact denormalize (by have hh := hn.ne; have ss := hs.ne'; apply mul_ne_zero (neg_ne_zero.mpr hh); exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hu)) (pow_ne_zero _ hm)) (pow_ne_zero _ ss)) z (off_factor hs.ne' q)

theorem on_identity (on : s*u = 1) : progressionIdentity s u v w := by
  obtain ⟨hv,hw⟩ := root_units hs lo hi null
  have t := transport_det (matchJ.on on)
  rw [scale_on,cols_on,rows_on] at t
  have z := remove_on hv hw t
  have h : 0 < u := by linarith
  simpa only [one_mul] using denormalize (r:=1) (by positivity)
    (z.trans (one_mul _).symm) (on_factor u (p.on u))

omit matchJ null in
theorem identities (data : Comparisons s u) : Jet.identities s u := by
  intro v w ev ew
  have n := (null_squares hi).mpr ⟨ev,ew⟩
  exact ⟨off_identity hs lo hi p (data v w ev ew) n,
    on_identity hs lo hi p (data v w ev ew) n⟩

end
end Ericksen.AppendixJ.Balance
