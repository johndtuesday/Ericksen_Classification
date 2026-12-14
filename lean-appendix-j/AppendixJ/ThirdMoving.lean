import AppendixJ.ThirdRanks
import AppendixJ.SectionTests

namespace Ericksen.AppendixJ.Third
open Section
noncomputable section
set_option maxHeartbeats 2600000

/-- The ordinary moving equations are required only on the indicated
list away from the two rank losses. On either rank divisor the
value of b is fixed. At s = u² the positive branch is handled by the
separate quartic and pole tests. The negative branch remains relative. -/
structure RelativeChecks (s u : ℝ) (values : Finset ℂ) : Prop where
  ordinary : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → a^2 ∈ values →
    a^2 ≠ -rankValue s u → a^2 ≠ rankValue s u → Relative s u a (ordinarySection a)
  plus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = -rankValue s u → Relative s u a plusSection
  minus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = rankValue s u → Relative s u a minusSection
  negative : ∀ a : ℂ, a^2 ≠ 11 → s = u^2 → a^2 = rankValue s u →
    Relative s u a minusCollisionSection

variable {s u : ℝ} (spec : Angle.Simple s u) {a : ℂ}
include spec

theorem relative_at {values : Finset ℂ} (checks : RelativeChecks s u values) (nz : a ≠ 0) (good : a^2 ≠ 11)
    (mem : a^2 = -rankValue s u ∨ a^2 = rankValue s u ∨ a^2 ∈ values) : Moving s u a (a^2) := by
  constructor
  · intro gp gm _ _
    have p := mt (plus_iff spec).mpr gp
    have m := mt (minus_iff spec).mpr gm
    exact checks.ordinary a nz good ((mem.resolve_left p).resolve_left m) p m
  · intro gp _ _ ne _
    refine checks.plus a good (fun h => ne ?_) ((plus_iff spec).mp gp)
    exact (plus_progression spec (by exact_mod_cast h) gp).2
  · intro gm _ _ ne _
    refine checks.minus a good (fun h => ne ?_) ((minus_iff spec).mp gm)
    exact (minus_progression spec (by exact_mod_cast h) gm).2
  · intro h ua _ _
    apply checks.negative a good h
    rw [progression_value spec (by exact_mod_cast h)]
    exact (eq_div_iff spec.u0).mpr (by rwa [mul_comm])

/-- Existing unrestricted polynomial tests can still be used.
The denominator splits in those tests are automatic on this domain. -/
theorem relative_of_all (pos : 0 < s) (u1 : u ≠ 1) (su : s ≠ u)
    (rows : ∀ z : ℂ, z ≠ 0 → z^2 ≠ 11 → z^2 ∈ candidates s u → Moving s u z (z^2)) :
    RelativeChecks s u (ordinaryValues s u) := by
  constructor
  · intro z nz good mem p m
    have r := rows z nz good ((split_list spec).mpr (Or.inr (Or.inr mem)))
    apply r.ordinary (mt (plus_iff spec).mp p) (mt (minus_iff spec).mp m) (pow_ne_zero _ nz)
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
      ordinary_denominator_cover (H := s-u) pos (sub_ne_zero.mpr u1) (z^2)
  · intro z good ne p
    have gp := (plus_iff spec).mpr p
    have nz : z ≠ 0 := fun h => (neg_ne_zero.mpr (rank_ne spec)) (by rw [← p,h]; norm_num)
    obtain ⟨h,k,_⟩ := plus_pivot_units spec.s1 spec.u0 gp
    have r := rows z nz good ((split_list spec).mpr (.inl p))
    refine r.plus gp h k (fun h => ne ?_) (plus_extra_unit pos u1 su gp)
    exact_mod_cast (plus_collision spec.s1 gp h).1
  · intro z good ne m
    have gm := (minus_iff spec).mpr m
    have nz : z ≠ 0 := fun h => rank_ne spec (by rw [← m,h]; norm_num)
    obtain ⟨h,k,_⟩ := minus_pivot_units spec.s1 spec.u0 gm
    have r := rows z nz good ((split_list spec).mpr (.inr (.inl m)))
    refine r.minus gm h k (fun h => ne ?_) (by positivity)
    exact_mod_cast (minus_collision spec.s1 gm h).1
  · intro z good eq m
    have gm := (minus_iff spec).mpr m
    have nz : z ≠ 0 := fun h => rank_ne spec (by rw [← m,h]; norm_num)
    have r := rows z nz good ((split_list spec).mpr (.inr (.inl m)))
    exact r.negative eq (minus_progression spec (by exact_mod_cast eq) gm).1
      (minus_pivot_units spec.s1 spec.u0 gm).1 good

end
end Ericksen.AppendixJ.Third
