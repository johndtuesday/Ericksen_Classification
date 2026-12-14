import AppendixJ.ThirdGraph32
import AppendixJ.ThirdGraph35
import AppendixJ.ThirdGraph53
import AppendixJ.ThirdGraph80
import AppendixJ.ThirdGraph113
import AppendixJ.ThirdGraph192

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

variable {s u : ℝ}

/-- All six corrected cubics, as functions on the full binary plane.
This identity does not need the choice of a root of the conic. -/
theorem value (c : Chart s u a) (i : Fin 6) (x T : ℂ) :
    (Polar.readings c).cube x T i =
    (Balance.binary (gap s u) (ratio s u) a i).value x T := by
  obtain ⟨t,rfl⟩ : ∃ t, T = 2*a*t :=
    ⟨T/(2*a), (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) c.nz)).symm⟩
  fin_cases i
  · exact actual32 c x t
  · exact actual35 c x t
  · exact actual53 c x t
  · exact actual80 c x t
  · exact actual113 c x t
  · exact actual192 c x t

theorem binary (c : Chart s u a) (i : Fin 6) :
    (Polar.readings c).binary i = Balance.binary (gap s u) (ratio s u) a i := by
  unfold Polar.Readings.binary
  simp_rw [value c]
  exact Polar.recover _

theorem profiles (s u : ℝ) (a : ℂ) : Balance.Profiles s u a :=
  Transverse.profiles_iff.mpr fun c => binary c

theorem comparison (d : (Angle.D s u).eval (a^2) ≠ 0) : Comparison s u a :=
  from_profiles d (profiles s u a)

theorem remainder (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    PlaneTest s u a := (plane_iff c d).mpr (comparison d)

theorem scalar_pair (d : (Angle.D s u).eval (a^2) ≠ 0) : Polar.Pairings s u a :=
  Balance.pairings d (profiles s u a)

end
end Ericksen.AppendixJ.Third
