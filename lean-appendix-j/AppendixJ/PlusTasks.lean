import AppendixJ.PlusContact
import AppendixJ.PlusLayer
import AppendixJ.RadixFinite

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Jet

/-- The earlier certificate interface and the plane restriction are
alternative sufficient tests. The choice may depend on the angle. -/
def Collision (s u : ℝ) (a : ℂ) :=
  BinaryTest s u a ∨
    ((collisionDenominator a ≠ 0 → QuarticData (fullSystem s u a) a) ∧
     (9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)))

/-- Six moving sections remain. Only the collision on G₊
needs additional fixed-section quartics and pole input. -/
structure Remaining (s u : ℝ) : Prop where
  endpoint : Radix.Gap.Sections s u
  minus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = Third.rankValue s u → Relative s u a minusSection
  negative : ∀ a : ℂ, a^2 ≠ 11 → s = u^2 → a^2 = Third.rankValue s u →
    Relative s u a minusCollisionSection
  collision : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → Collision s u a

def Tasks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Remaining s u

theorem earlier (p : Radix.Tasks) : Tasks := by
  intro s u h k g f t
  have d := p s u h k g f t
  exact ⟨d.endpoint,d.minus,d.negative,fun a e v => Or.inr ⟨d.quartics a e v,d.poles a e v⟩⟩

variable {s u : ℝ} {I : Ideal P} [I.IsPrime] (spec : Angle.Simple s u)
    (inc : finiteIdeal (ascending s u) ≤ I) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    (p : Remaining s u)
include spec inc large p

/-- On a hypothetical large component the G₊ field of MixingRows
can be discharged by exclusion, using the reordered six-square proof. -/
theorem chart_rows : ChartRows I s u := by
  refine ⟨Third.independent spec inc,?_,?_⟩
  · intro hit
    have e := Radix.Gap.endpoint p.endpoint
    exact ⟨_,e.elim,fun x => (e.first x).rows inc hit,fun x => (e.second x).rows inc hit,
      fun x => (e.third x).rows inc hit,fun x y => (e.gap x y).rows inc hit⟩
  intro a ha good hit
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro gp gm _ _
    exact ((contact spec inc large ha hit).elim
      (mt (Third.plus_iff spec).mpr gp) (mt (Third.minus_iff spec).mpr gm)).elim
  · intro gp _ _ ne _
    have h := collision_only spec inc large hit ((Third.plus_iff spec).mp gp)
    exact (ne (Third.plus_progression spec (by exact_mod_cast h) gp).2).elim
  · intro gm _ _ ne _
    have off : s ≠ u^2 := fun h => ne
      (Third.minus_progression spec (by exact_mod_cast h) gm).2
    exact (p.minus a good off ((Third.minus_iff spec).mp gm)).rows inc hit
  · intro eq ua den
    rcases p.collision a eq ua with test | rows
    · obtain ⟨c,h⟩ := at_collision spec eq ua
      exact ((not_le_of_gt large) (binary_bound c h test inc hit)).elim
    exact collision_section inc hit (rows.1 den)
  · intro eq ua pole
    rcases p.collision a eq ua with test | rows
    · obtain ⟨c,h⟩ := at_collision spec eq ua
      exact ((not_le_of_gt large) (binary_bound c h test inc hit)).elim
    apply pole_section inc hit
    apply rows.2
    rcases pole with f | g
    · left
      simpa using (collision_quartic_zero ua 9 26 9).mpr f
    · right
      simpa using (collision_quartic_zero ua 1 6 1).mpr (by simpa using g)
  · intro h ua _ _
    refine (p.negative a good h ?_).rows inc hit
    rw [Third.progression_value spec (by exact_mod_cast h)]
    exact (eq_div_iff spec.u0).mpr (by rwa [mul_comm])

omit spec inc large p in
theorem finite (data : Tasks) : Jet.finiteTests := by
  intro s u pos up s1 u1 su I minI large _
  letI := minI.1.1
  exact chart_rows (Angle.of_real pos up s1 u1 su) minI.1.2 large (data s u pos up s1 u1 su)

end
end Ericksen.AppendixJ.Plus
