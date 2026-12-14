import Ericksen.FixedPhysicalTwist

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Frame Ericksen.Plane.CylinderModes
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- The active principal labels at a point, retaining the original labels. -/
def twistSupport (T : Fin 3 → X → ℝ) (x : X) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => T i x ≠ 0)

/-- Continuity keeps every currently nonzero principal twist nonzero on
one common neighborhood, including when the mark has more than one active label. -/
theorem twist_support_persists {T : Fin 3 → X → ℝ} {x : X}
    (cont : ∀ i, ContinuousAt (T i) x) : ∀ᶠ y in 𝓝 x, twistSupport T x ⊆ twistSupport T y := by
  have each (i) : ∀ᶠ y in 𝓝 x, T i x≠0 → T i y≠0 := by
    by_cases h : T i x≠0
    · exact ((cont i).eventually_ne h).mono fun _ nz _ => nz
    · exact Eventually.of_forall fun _ nz => (h nz).elim
  filter_upwards [eventually_all.mpr each] with y hy
  simpa [twistSupport,Finset.subset_iff] using hy

/-- A local upper bound on the number of active labels and the exclusion of
open charts attaining it lower the bound by one at every point of the open patch. -/
theorem lower_twist_count {T : Fin 3 → X → ℝ} {U : Set X} (op : IsOpen U)
    (reg : ∀ x∈U, ∀ i, ContinuousAt (T i) x) {n : ℕ}
    (upper : ∀ y∈U,(twistSupport T y).card≤n+1)
    (exclude : ∀ y∈U, ¬ ∀ᶠ z in 𝓝 y,(twistSupport T z).card=n+1) :
    ∀ y∈U,(twistSupport T y).card≤n := by
  intro y hy
  by_contra! big
  apply exclude y hy
  filter_upwards [op.mem_nhds hy, twist_support_persists (reg y hy)] with z hz sub
  have := Finset.card_le_card sub
  have := upper z hz
  omega

/-- Appendix E's open-set return. Given one zero at every point, the exclusions
of open two-twist and one-twist charts imply that every label vanishes throughout U. -/
theorem all_twists_zero_of_chart_exclusions {T : Fin 3 → X → ℝ} {U : Set X} (op : IsOpen U)
    (reg : ∀ x∈U, ∀ i, ContinuousAt (T i) x) (zero : ∀ x∈U, ∃ i,T i x=0)
    (two : ∀ y∈U, ¬ ∀ᶠ z in 𝓝 y,(twistSupport T z).card=2)
    (one : ∀ y∈U, ¬ ∀ᶠ z in 𝓝 y,(twistSupport T z).card=1) : ∀ y∈U, ∀ i,T i y=0 := by
  have atMost (y) (hy : y∈U) : (twistSupport T y).card ≤ 2 := by
    obtain ⟨i,hi⟩ := zero y hy
    have sub : twistSupport T y ⊂ Finset.univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      intro eq
      have mem : i∈twistSupport T y := eq ▸ Finset.mem_univ _
      simp [twistSupport,hi] at mem
    have bound : (twistSupport T y).card < 3 := by simpa using Finset.card_lt_card sub
    omega
  have cap := lower_twist_count op reg (n:=0) (lower_twist_count op reg (n:=1) atMost two) one
  intro y hy i
  have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (cap y hy))
  have absent : i ∉ twistSupport T y := by simp [empty]
  simpa [twistSupport] using absent

/-- Physical return from the G–I geometric conclusion to a zero-twist germ,
conditional on the two local chart exclusions in D and E and DimensionBound d. -/
theorem physical_zero_twist_return {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d)
    (two : ∀ᶠ y in 𝓝 f.point, ¬ ∀ᶠ z in 𝓝 y,(twistSupport (principalTwist f.axes) z).card=2)
    (one : ∀ᶠ y in 𝓝 f.point, ¬ ∀ᶠ z in 𝓝 y,(twistSupport (principalTwist f.axes) z).card=1) :
    ∀ᶠ z in 𝓝 f.point, ∀ i,principalTwist f.axes i z=0 := by
  obtain ⟨j,van⟩ := dimension_bound_fixed_twist_germ f pos inj bound
  have analytic (i) := (pole_signed_twist_analytic
    (physical_column_analytic f (isolated_both_rulers pos inj).1 pos inj) i).eventually_analyticAt
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (((eventually_all.mpr analytic).and van).and (two.and one))
  apply mem_of_superset (op.mem_nhds mem)
  exact all_twists_zero_of_chart_exclusions op (fun _ h i => ((sub h).1.1 i).continuousAt)
    (fun _ h => ⟨j,(sub h).1.2⟩) (fun _ h => (sub h).2.1) (fun _ h => (sub h).2.2)

end
end Ericksen.OneTwist
