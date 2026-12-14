import AppendixJ.AxialApproximation

/-! Replace the ideal test for an approximate solution by the seven
coefficient tests used for a polynomial path. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

variable {s u : ℝ} {a : ℂ} {d : ℕ} {z : Path} {y : Y}

theorem origin_power (q : Polynomial ℂ) : q ∈ origin^d ↔ ∀ j < d, q.coeff j = 0 := by
  rw [origin,Ideal.span_singleton_pow,Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff]

theorem check_seven (hz : z 0 = 0) (hs : z 1 = 0) (hc : z 4 = 0) :
    pivots s u a ≤ Ideal.comap (aeval z) (origin^d) ↔
      ∀ i : Fin 7, ∀ j < d, (aeval z (Pivot.raw s u a (Plus.seven i))).coeff j = 0 := by
  rw [pivots,sup_le_iff]
  have cuts : Pivot.cuts ≤ Ideal.comap (aeval z) (origin^d) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl) <;> simp [Ideal.mem_comap,hz,hs,hc]
  rw [and_iff_right cuts,Ideal.span_le]
  constructor
  · intro h i
    exact (origin_power _).mp (h (Set.mem_range_self i))
  · rintro h _ ⟨i,rfl⟩
    exact (origin_power _).mpr (h i)

theorem along (hz : z 0 = 0) (hs : z 1 = 0) (hc : z 4 = 0)
    (h0 : ∀ i, (z i).coeff 0 = 0)
    (free : ∀ i, z (collisionSlots.free i) = Polynomial.C (y i) * Polynomial.X)
    (pivot : ∀ i : Fin 7, ∀ j < d, (aeval z (Pivot.raw s u a (Plus.seven i))).coeff j = 0) :
    Approx s u a d y z := by
  refine ⟨?_,funext free,(check_seven hz hs hc).mpr pivot⟩
  intro i
  have h : z i ∈ origin^1 := (origin_power _).mpr (by
    intro j hj
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
    exact h0 i)
  simpa using h

end
end Ericksen.AppendixJ.Axial
