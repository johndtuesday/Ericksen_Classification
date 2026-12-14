import AppendixJ.EndptSections
import AppendixJ.SweepLabels
import AppendixJ.UnmixMatch29
import AppendixJ.UnmixMatch43
import AppendixJ.UnmixMatch44
import AppendixJ.UnmixMatch47
import AppendixJ.UnmixMatch51
import AppendixJ.UnmixMatch53
import AppendixJ.UnmixMatch56
import AppendixJ.UnmixMatch113
import AppendixJ.UnmixMatch145
import AppendixJ.UnmixMatch178
import AppendixJ.UnmixMatch179
import AppendixJ.UnmixMatch190
import AppendixJ.UnmixMatch192
import AppendixJ.UnmixMatch199
import AppendixJ.UnmixMatch212

/-! The common plane comparisons imply all four relative sections.
The three denominators need not be nonzero simultaneously. -/
namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ}

/-- The fifteen rows in the order specified by Ends.outstanding_indices. -/
theorem remaining (spec : Angle.Simple s u) : Ends.Remaining s u := by
  intro k
  fin_cases k
  · exact comparison29 spec
  · exact comparison43 spec
  · exact comparison44 spec
  · exact comparison47 spec
  · exact comparison51 spec
  · exact comparison53 spec
  · exact comparison56 spec
  · exact comparison113 spec
  · exact comparison145 spec
  · exact comparison178 spec
  · exact comparison179 spec
  · exact comparison190 spec
  · exact comparison192 spec
  · exact comparison199 spec
  · exact comparison212 spec

/-- All forty identities on the same ten-dimensional plane, before any cut. -/
theorem comparison (spec : Angle.Simple s u) : Ends.Comparison s u :=
  Ends.complete spec (remaining spec)

theorem sections (spec : Angle.Simple s u) : Gap.Sections s u :=
  Ends.sections spec (remaining spec)

theorem endpoint (spec : Angle.Simple s u) : Endpoint s u (Gap.denominators s u) :=
  Gap.endpoint (sections spec)

/-- At a positive spectrum at least one pair of measurements works.
The fourth pair covers the only possible common failure, h = 2. -/
theorem available (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u) :
    Relative s u 0 endpointFirst ∨ Relative s u 0 endpointSecond ∨
    Relative s u 0 endpointThird ∨ (s = 2*u-1 ∧ Relative s u 0 endpointGap) := by
  have t := endpoint (Angle.of_real hs hu s1 u1 su)
  rcases endpoint_cover hs s1 u1 su t.elim with x | x | x | ⟨e,_,n⟩
  · exact .inl (t.first x)
  · exact .inr (.inl (t.second x))
  · exact .inr (.inr (.inl (t.third x)))
  · exact .inr (.inr (.inr ⟨e,t.gap e n⟩))

/-- All six ordered pairs, including the two middle-axis orders even
when the spectrum is in geometric progression. -/
theorem orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1) :
    Sweep.sixOrders Gap.Sections s u := by
  have sp := zero_lt_one.trans hs
  have us := lo.trans hs
  have i : 1/s ≠ 1 := mt (div_eq_one_iff_eq sp.ne').mp hs.ne
  have j : u/s ≠ 1 := mt (div_eq_one_iff_eq sp.ne').mp us.ne
  have k : 1/u ≠ 1 := mt (div_eq_one_iff_eq hu.ne').mp lo.ne'
  have l : s/u ≠ 1 := mt (div_eq_one_iff_eq hu.ne').mp us.ne'
  have b : 1/s ≠ u/s := (div_lt_div_of_pos_right lo sp).ne'
  have d : 1/u ≠ s/u := (div_lt_div_of_pos_right hs hu).ne
  exact ⟨sections (Angle.of_real sp hu hs.ne' lo.ne us.ne'),
    sections (Angle.of_real (by positivity) (by positivity) i j b),
    sections (Angle.of_real hu sp lo.ne hs.ne' us.ne),
    sections (Angle.of_real (by positivity) (by positivity) k l d),
    sections (Angle.of_real (by positivity) (by positivity) j i b.symm),
    sections (Angle.of_real (by positivity) (by positivity) l k d.symm)⟩

theorem rows {I : Ideal P} (spec : Angle.Simple s u)
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint 0 ∈ zeroLocus I) :
    UnmixedRows I s u hit (Gap.denominators s u) := by
  have t := endpoint spec
  exact ⟨t.elim,fun n => (t.first n).rows inc hit,fun n => (t.second n).rows inc hit,
    fun n => (t.third n).rows inc hit,fun e n => (t.gap e n).rows inc hit⟩

/-- Separate the local argument from the question of whether the
component contains the whole line. -/
theorem component_bound (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1)
    (su : s ≠ u) {I : Ideal P} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (hit : cylinderPoint 0 ∈ zeroLocus I) (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  have t := rows (Angle.of_real hs hu s1 u1 su) inc hit
  exact endpoint_component_bound I hit outside hs s1 u1 su t.elim
    t.first t.second t.third t.gap

end
end Ericksen.AppendixJ.Unmixed
