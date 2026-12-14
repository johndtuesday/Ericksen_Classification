import AppendixJ.ThirdCharts

namespace Ericksen.AppendixJ.Third
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 230000

/-- The ratio is read after carrying the axis to position 2. The
other two permutations exchange the active coefficients and negate
both. Both conventions give coordinates on the same projective line. -/
def mixing (m : Fin 3) (a b : ℂ) :=
  if m = 2 then direction a b else direction b a

def axisSet (d : Fin 3 → ℂ) (m : Fin 3) : Finset (Option ℂ) :=
  ![exceptions (d ∘ reverseAxes),exceptions (d ∘ planarAxes ∘ reverseAxes),exceptions d] m

theorem direction_neg (a b : ℂ) : direction (-a) (-b) = direction a b := by
  simp [direction]

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem axis_card (pos : F.positive) (m : Fin 3) : (axisSet F.d m).card ≤ 38 := by
  fin_cases m
  · exact exceptions_card (F.change true) (F.positive_change true pos)
  · exact exceptions_card ((F.change false).change true)
      ((F.change false).positive_change true (F.positive_change false pos))
  · exact exceptions_card F pos

theorem axis_hit [IsDomain A] (test : OneChart) (full : F.full) (pos : F.positive)
    (large : 3 < Algebra.trdeg ℂ A) {m : Fin 3} {a b : ℂ} (cyl : F.cyl m a b) :
    mixing m a b ∈ axisSet F.d m := by
  fin_cases m
  · have h := two_orders (F.change true) test (F.change_full true full)
      (F.positive_change true pos) large (F.first_axis cyl)
    rw [direction_neg] at h
    exact h
  · have h := two_orders ((F.change false).change true) test
      ((F.change false).change_full true (F.change_full false full))
      ((F.change false).positive_change true (F.positive_change false pos)) large
      ((F.change false).first_axis (F.second_axis cyl))
    rw [direction_neg] at h
    exact h
  · exact two_orders F test full pos large cyl

/-- A normalized positive triple can be used to count angles even
if no component of dimension greater than three exists. -/
theorem count_axes {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (m : Fin 3) :
    (axisSet ![(s:ℂ),1,(u:ℂ)] m).card ≤ 38 := by
  have sp : 0 < s := zero_lt_one.trans hs
  have us := lo.trans hs
  fin_cases m
  · change (exceptionalAngles (Angle.exceptional ((u:ℂ)/1) ((s:ℂ)/1))).card ≤ 38
    rw [div_one,div_one]
    exact (Angle.of_real hu sp lo.ne hs.ne' us.ne).angle_counts.1
  · change (exceptionalAngles (Angle.exceptional ((u:ℂ)/s) (1/(s:ℂ)))).card ≤ 38
    rw [← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_div]
    exact (Angle.of_real (div_pos hu sp) (div_pos zero_lt_one sp)
      (mt (div_eq_one_iff_eq sp.ne').mp us.ne) (mt (div_eq_one_iff_eq sp.ne').mp hs.ne)
      (mt (div_left_inj' sp.ne').mp lo.ne)).angle_counts.1
  · change (exceptionalAngles (Angle.exceptional ((s:ℂ)/1) ((u:ℂ)/1))).card ≤ 38
    rw [div_one,div_one]
    exact (Angle.of_real sp hu hs.ne' lo.ne us.ne').angle_counts.1

end
end Ericksen.AppendixJ.Third
