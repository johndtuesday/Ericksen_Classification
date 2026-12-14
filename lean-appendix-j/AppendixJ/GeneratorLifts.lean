import AppendixJ.AxisLifts

namespace Ericksen.AppendixJ

/-- All solutions with the bracket, direction, and dilation rate fixed.
Off the axes the higher right-hand side can depend arbitrarily on q.
On an axis we need its affine dependence on the one remaining slot. -/
theorem generator_lifts_bound {a b c h : ℂ} (hn : h ≠ 0) (h1 : h ≠ 1)
    (dir : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (S : Set ((Fin 6 → ℂ) × (Fin 2 → ℂ))) (rhs : Fin 9 → ℂ)
    (lower : ∀ z ∈ S, generatorRows a b c h z.1 = rhs)
    (higher : ∃ H : (Fin 6 → ℂ) → (Fin 6 → ℂ), ∀ z ∈ S, higherRows a b c h z.2 = H z.1)
    (prolong : ∀ j, AxisSlot a b c j → ∃ (V W : Fin 6 → ℂ) (L K D E : ℂ),
      ∀ z ∈ S, higherRows a b c h z.2 = V + z.1 j • W ∧ AxisRow L K D E (z.1 j) z.2) :
    S.encard ≤ 2 ∧ (OffAxis a b c → S.Subsingleton) := by
  have uniq (off : OffAxis a b c) : S.Subsingleton := by
    obtain ⟨H,eq⟩ := higher
    intro x hx y hy
    have same := off_axis_unique hn h1 off ((lower x hx).trans (lower y hy).symm)
    apply Prod.ext same
    apply higher_rows_injective hn dir
    rw [eq x hx,eq y hy,same]
  refine ⟨?_,uniq⟩
  rcases axis_or_off dir with off | ⟨j,axis⟩
  · exact (Set.encard_le_one_iff_subsingleton.mpr (uniq off)).trans (by norm_num)
  · obtain ⟨V,W,L,K,D,E,rows⟩ := prolong j axis
    exact axis_lifts_bound hn h1 axis rhs V W L K D E S
      (fun z hz => ⟨lower z hz,rows z hz⟩)

/-- After eliminating the six bend rows, a nonzero residual twist
coefficient determines the dilation rate. Otherwise all three twists
are the prescribed values from the bend rows. -/
theorem residual_rate_alternative (x target coeff rhs : Fin 3 → ℂ)
    (residual : ∀ i, coeff i = x i - target i) :
    x = target ∨ {r : ℂ | ∀ i, coeff i * r = rhs i}.Subsingleton := by
  by_cases eq : x = target
  · exact Or.inl eq
  obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
  have nz : coeff i ≠ 0 := by rw [residual]; exact sub_ne_zero.mpr ne
  exact Or.inr (fun _ ha _ hb => mul_left_cancel₀ nz ((ha i).trans (hb i).symm))

end Ericksen.AppendixJ
