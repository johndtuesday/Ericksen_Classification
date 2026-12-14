import AppendixJ.RadixBridge
import AppendixJ.RadixOff
import AppendixJ.RadixAllColumns

namespace Ericksen.AppendixJ.Radix
open Jet Balance
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

attribute [local irreducible] matrixOff matrixOn matrixAt rows heisenbergMinor
variable {s u : ℝ} {v w : ℂ} (hs : 0 < s) (lo : s < 1) (hi : 1 < u)
include hs lo hi

/-- Unlike the nonvanishing argument, the ordinary entry comparisons
work even when the stretches lie on the progression. -/
theorem ordinary_entries (null : jointNullCenter (s:ℂ) u ![1,v,w]) :
    Entries s u v w heisenbergOrdinaryRows heisenbergOrdinaryColumns
      (rowOffSign v w) (colOffSign v w) (offScale s ((s-1)/(u-1)) u)
      (matrixOff ((s-1)/(u-1)) u) := by
  obtain ⟨a,b⟩ := (null_squares hi).mp null
  exact fun i j => off_entry hs lo hi a b (ordinary_all i j)

theorem comparisons : Comparisons s u := by
  intro v w ev ew
  exact ⟨fun _ => ordinary_entries hs lo hi ((null_squares hi).mpr ⟨ev,ew⟩),
    fun on i j => on_entry hs lo hi ev ew on (special_all i j)⟩

theorem identities : Jet.identities s u := minors hs lo hi (comparisons hs lo hi)

theorem center : Sweep.OneCenter s u := Sweep.one_center hi (comparisons hs lo hi)

theorem ordered_minor {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
    (d : F.d = ascending s u) : Nonempty (OrderedMinor F s u) :=
  Jet.ordered F d hs lo hi (Jet.select_center hi (identities hs lo hi))

variable (null : jointNullCenter (s:ℂ) u ![1,v,w])
include null

/-- On the actual (uncleared) Jacobian the first minor fails exactly on
the progression. The two root signs do not change this locus. -/
theorem ordinary_zero_iff : Jet.ordinary s u v w = 0 ↔ s*u = 1 := by
  obtain ⟨a,b⟩ := (null_squares hi).mp null
  constructor
  · exact fun z => by
      by_contra off
      exact ordinary_nonzero hs lo hi null off ((identities hs lo hi v w a b).1 off) z
  intro on
  have r := transport_det (ordinary_entries hs lo hi null)
  rw [scale_off,cols_off,(zero_locus hs lo hi).mpr on,Complex.ofReal_zero,mul_zero] at r
  obtain ⟨v0,w0⟩ := root_units hs lo hi null
  obtain ⟨hh,h1,u0,_⟩ := heisenberg_chamber hs lo hi
  have nz : (( ((s-1)/(u-1))^6*u^11*((s-1)/(u-1)-1)^11*s^9 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 6 hh.ne) (pow_ne_zero 11 u0)) (pow_ne_zero 11 h1)) (pow_ne_zero 9 hs.ne')
  exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_left nz)).resolve_left
    (mul_ne_zero (pow_ne_zero 6 v0) (pow_ne_zero 8 w0))

theorem actual_minors :
    (s*u ≠ 1 → Jet.ordinary s u v w ≠ 0) ∧ (s*u = 1 → Jet.progression s u v w ≠ 0) := by
  obtain ⟨a,b⟩ := (null_squares hi).mp null
  exact ⟨(ordinary_zero_iff hs lo hi null).not.mpr,
    fun e => progression_nonzero hi ((identities hs lo hi v w a b).2 e)⟩

theorem kernel_bound : Module.finrank ℂ (LinearMap.ker
    (matrixAt (ascending s u) (heisenbergState v w)).mulVecLin) ≤ 3 :=
  Jet.kernel_bound hs lo hi (identities hs lo hi) null

theorem dimension {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)
    (d : F.d = ascending s u) (full : F.full) (hit : F.center v w) :
    Algebra.trdeg ℂ A ≤ 3 :=
  Jet.frame_bound F d full hs lo hi (identities hs lo hi) null hit

end
end Ericksen.AppendixJ.Radix
