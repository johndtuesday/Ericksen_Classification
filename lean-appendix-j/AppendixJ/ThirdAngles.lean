import AppendixJ.AngleInput

namespace Ericksen.AppendixJ.Third
open Polynomial Angle
noncomputable section
set_option maxHeartbeats 2100000

/-- A conservative list for the independent section alone. The paper's
two-chart count omits the extra pivot J′. Here it is retained so that
all tests outside this list use the same six equations. -/
def remaining (s u : ℂ) := exceptional s u * alt s u

def candidates (s u : ℂ) : Finset ℂ := by
  classical
  exact (remaining s u).roots.toFinset

variable {s u a b : ℂ} (spec : Simple s u)
include spec

theorem remaining_ne : remaining s u ≠ 0 :=
  mul_ne_zero spec.exceptional_ne spec.auxiliary.2.nz

theorem degree : (remaining s u).natDegree = 20 := by
  rw [remaining,natDegree_mul spec.exceptional_ne spec.auxiliary.2.nz,
    spec.degrees.2.2.2,spec.auxiliary.2.degree]

theorem count : (candidates s u).card ≤ 20 := by
  classical
  rw [← degree spec]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem member : b ∈ candidates s u ↔ (remaining s u).eval b = 0 := by
  classical
  simp [candidates,mem_roots (remaining_ne spec),IsRoot.def]

/-- The two signs at a fixed nonzero b are kept together. -/
theorem off_list (nz : a ≠ 0) (off : a^2 ∉ candidates s u) :
    regular s u (a^2) ∧ (alt s u).eval (a^2) ≠ 0 ∧ TiltIsolation (input spec) a := by
  rw [member spec] at off
  simp only [remaining,exceptional,reduced,eval_mul,mul_eq_zero,not_or] at off
  obtain ⟨⟨⟨p,f⟩,e⟩,j⟩ := off
  have reg : regular s u (a^2) := ⟨pow_ne_zero _ nz,p⟩
  refine ⟨reg,j,fun _ _ q c => conic_cubic_isolation q c ?_⟩
  exact fun bad => ((obstruction_zero spec reg).mp bad).elim e f

end
end Ericksen.AppendixJ.Third
