import AppendixJ.TransDisplacement
import AppendixJ.TransGraph
import AppendixJ.TransConic

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Polar
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

variable {s u : ℝ} {a : ℂ}

def reference (s u a : ℂ) :=
  (Balance.model (gap s u) (ratio s u) a).total (proposed s u a)

/-- The remaining comparison for this choice of multipliers. Only the
remainder of a single binary cubic enters. -/
def Comparison (s u : ℝ) (a : ℂ) : Prop :=
  ∀ c : Chart s u a, SameRemainder (Angle.conicB s u (a^2)) (Angle.conicC s u (a^2))
    (readPlane a (sectionRow c (proposed s u a))) (reference s u a)

theorem comparison_iff (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Comparison s u a ↔ Pairings s u a := by
  constructor
  · intro h c
    have e := h c
    rw [weighted_plane] at e
    refine ⟨fun _ _ _ => vanishing c d _,?_⟩
    rw [e.1,e.2]
    exact Balance.model_cubic (Balance.chart_spectrum c) (Balance.domain c d)
  · intro h c
    obtain ⟨_,u1,u2⟩ := h c
    obtain ⟨v1,v2⟩ := Balance.model_cubic (Balance.chart_spectrum c) (Balance.domain c d)
    have nz : divisor s u a ≠ 0 := mul_ne_zero (pow_ne_zero 2 c.nz) (pow_ne_zero 2 d)
    rw [weighted_plane]
    exact ⟨mul_left_cancel₀ nz (u1.trans v1.symm),mul_left_cancel₀ nz (u2.trans v2.symm)⟩

theorem from_profiles (d : (Angle.D s u).eval (a^2) ≠ 0) (h : Balance.Profiles s u a) :
    Comparison s u a :=
  (comparison_iff d).mpr (Balance.pairings d h)

/-- The comparison may be made directly on the corrected coframe values.
A linear multiple of the conic is immaterial. -/
theorem comparison_on_plane (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Comparison s u a ↔ ∀ c : Chart s u a, ∃ l n : ℂ, ∀ x t,
      pairing (proposed s u a) ((readings c).cube x t) - (reference s u a).value x t =
        (l*x+n*t)*(x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2) := by
  unfold Comparison
  apply forall_congr'
  intro c
  rw [multiple_iff]
  simp only [weighted_plane,cubic_value c d]

/-- With two distinct roots the graph can be tested directly at
those two directions. The repeated case is covered by repeated. -/
theorem two_values (d : (Angle.D s u).eval (a^2) ≠ 0) {r t : ℂ}
    (ne : r ≠ t) (sum : Angle.conicB s u (a^2) = -(r+t))
    (prod : Angle.conicC s u (a^2) = r*t) :
    Comparison s u a ↔ ∀ c : Chart s u a, ∀ x, x = r ∨ x = t →
      pairing (proposed s u a) ((readings c).cube x 1) = (reference s u a).value x 1 := by
  unfold Comparison
  apply forall_congr'
  intro c
  rw [sum,prod,distinct _ _ ne,weighted_plane]
  simp only [cubic_value c d]
  constructor
  · rintro ⟨h,k⟩ x (rfl|rfl)
    · exact h
    · exact k
  · intro h
    exact ⟨h r (Or.inl rfl),h t (Or.inr rfl)⟩


/-- Four evaluations suffice and the inverse chosen for the graph has
disappeared. All the entries in this expression are explicit. -/
def combined (s u : ℝ) (a : ℂ) :=
  interpolate (fun x t => pairing (proposed s u a) (correctedCube s u a x t))

theorem combined_eq (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    combined s u a = readPlane a (sectionRow c (proposed s u a)) := by
  unfold combined
  have eq : (fun x t => pairing (proposed s u a) (correctedCube s u a x t)) =
      ((readings c).total (proposed s u a)).value := by
    funext x t
    rw [← computed_cube c,cubic_value c d]
  rw [eq,recover,weighted_plane]

def PlaneTest (s u : ℝ) (a : ℂ) : Prop :=
  SameRemainder (Angle.conicB s u (a^2)) (Angle.conicC s u (a^2))
    (combined s u a) (reference s u a)

theorem from_plane (d : (Angle.D s u).eval (a^2) ≠ 0) (h : PlaneTest s u a) :
    Comparison s u a := by
  intro c
  rw [← combined_eq c d]
  exact h

theorem plane_iff (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) :
    PlaneTest s u a ↔ Comparison s u a := by
  refine ⟨from_plane d,fun h => ?_⟩
  rw [PlaneTest,combined_eq c d]
  exact h c

end
end Ericksen.AppendixJ.Transverse
