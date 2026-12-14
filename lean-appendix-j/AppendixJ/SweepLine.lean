import AppendixJ.SweepContact
import AppendixJ.SweepCount
import AppendixJ.ThirdAxes

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Third
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The list is defined before choosing a component. -/
def exceptions (d : Fin 3 → ℂ) := possible (d 0/d 1) (d 2/d 1)

def axisSet (d : Fin 3 → ℂ) (m : Fin 3) : Finset (Option ℂ) :=
  ![exceptions (d ∘ reverseAxes),exceptions (d ∘ planarAxes ∘ reverseAxes),exceptions d] m

theorem axis_card (d : Fin 3 → ℂ) (m : Fin 3) : (axisSet d m).card ≤ 6 := by
  fin_cases m <;> exact count _ _

theorem axis_size {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (m : Fin 3) :
    (axisSet ![(s:ℂ),1,(u:ℂ)] m).card = 6 := by
  have sp : 0 < s := zero_lt_one.trans hs
  have us := lo.trans hs
  fin_cases m
  · change (possible ((u:ℂ)/1) ((s:ℂ)/1)).card = 6
    rw [div_one,div_one]
    exact size (Angle.of_real hu sp lo.ne hs.ne' us.ne)
  · change (possible ((u:ℂ)/s) (1/(s:ℂ))).card = 6
    rw [← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_div]
    exact size (Angle.of_real (div_pos hu sp) (div_pos zero_lt_one sp)
      (mt (div_eq_one_iff_eq sp.ne').mp us.ne) (mt (div_eq_one_iff_eq sp.ne').mp hs.ne)
      (mt (div_left_inj' sp.ne').mp lo.ne))
  · change (possible ((s:ℂ)/1) ((u:ℂ)/1)).card = 6
    rw [div_one,div_one]
    exact size (Angle.of_real sp hu hs.ne' lo.ne us.ne')

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] (F : LabelFrame A)
    (full : F.full) (pos : F.positive) (large : 3 < Algebra.trdeg ℂ A)
include full pos large

theorem finite_hit {a : ℂ} (nz : a ≠ 0) (hit : cylinderPoint a ∈ zeroLocus F.relations) :
    rankLoss (F.d 0/F.d 1) (F.d 2/F.d 1) (a^2) := by
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := F.normalize pos
  letI := F.relations_prime
  rw [← (F.presentation full).trdeg_eq] at large
  rw [p,q]
  exact contact (Angle.of_real hs hu s1 u1 su) (Jet.normalized_le F p q) large nz hit

theorem line_hit {a b : ℂ} (cyl : F.cyl 2 a b) : direction a b ∈ exceptions F.d := by
  rw [exceptions,direction]
  split
  · simp [possible,exceptionalAngles]
  rename_i nb
  rw [member]
  exact or_iff_not_imp_left.mpr fun nz => finite_hit F full pos large nz (F.chart_hit cyl nb)

theorem axis_hit {m : Fin 3} {a b : ℂ} (cyl : F.cyl m a b) :
    mixing m a b ∈ axisSet F.d m := by
  fin_cases m
  · have h := line_hit (F.change true) (F.change_full true full)
      (F.positive_change true pos) large (F.first_axis cyl)
    rw [direction_neg] at h
    exact h
  · have h := line_hit ((F.change false).change true)
      ((F.change false).change_full true (F.change_full false full))
      ((F.change false).positive_change true (F.positive_change false pos)) large
      ((F.change false).first_axis (F.second_axis cyl))
    rw [direction_neg] at h
    exact h
  · exact line_hit F full pos large cyl

theorem frame_contact {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    ∃ (G : LabelFrame A) (t : ℂ), F.charts G ∧ t^2 ≠ 11 ∧
      cylinderPoint t ∈ zeroLocus G.relations ∧
      (t = 0 ∨ rankLoss (G.d 0/G.d 1) (G.d 2/G.d 1) (t^2)) := by
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  exact ⟨G,t,rel,good,hit,or_iff_not_imp_left.mpr fun nt =>
    finite_hit G (F.chart_full full rel) (F.chart_positive pos rel) large nt hit⟩

end
end Ericksen.AppendixJ.Sweep
