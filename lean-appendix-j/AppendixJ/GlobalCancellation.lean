import AppendixJ.PoleCover

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
variable {Y K : Type} [Field K] [Algebra ℂ K] {O : Y → Subring K}
  (U : ∀ y, ResidueCoordinate (O y))

include U in
/-- A generic linear combination has precisely the union of the pole sets. -/
theorem polar_combination (a f : K) (S : Finset Y)
    (marked : ∀ y, y ∈ S ↔ a ∉ O y ∨ f ∉ O y) :
    ∃ h : K, h ≠ 0 ∧ (∀ y ∈ S, h ∉ O y) ∧ ∀ y ∉ S, h ∈ O y := by
  classical
  by_cases ne : S.Nonempty
  · let t := fun c => a + algebraMap ℂ K c * f
    have inj (i : ↥S) (c d : ℂ) (hc : t c ∈ O i.val) (hd : t d ∈ O i.val) : c = d := by
      by_contra neq
      have sub := (O i.val).sub_mem hc hd
      have eq : t c - t d = algebraMap ℂ K (c-d) * f := by
        simp only [t,map_sub,sub_mul,add_sub_add_left_eq_sub]
      rw [eq] at sub
      have hf := (O i.val).mul_mem ((U i.val).scalar (c-d)⁻¹) sub
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr neq),map_one,one_mul] at hf
      have ha := (O i.val).sub_mem hc ((O i.val).mul_mem ((U i.val).scalar c) hf)
      simp only [t,add_sub_cancel_right] at ha
      exact ((marked _).mp i.property).elim (· ha) (· hf)
    obtain ⟨c,h⟩ := avoid_scalars (fun i : ↥S => fun c => t c ∈ O i.val) inj
    obtain ⟨z,hz⟩ := ne
    refine ⟨t c,fun e => h ⟨z,hz⟩ (e.symm ▸ (O z).zero_mem),fun y hy => h ⟨y,hy⟩,fun y hy => ?_⟩
    rw [marked,not_or,not_not,not_not] at hy
    exact (O y).add_mem hy.1 ((O y).mul_mem ((U y).scalar c) hy.2)
  · exact ⟨1,one_ne_zero,fun y hy => (ne ⟨y,hy⟩).elim,fun y _ => (O y).one_mem⟩

/-- The trace formula summed over all possible poles. -/
theorem global_cancellation (poles : ∀ a : K, {y | a ∉ O y}.Finite)
    (approx : ∀ S : Finset Y, ∀ v : ↥S → K, ∃ a : K, ∀ i : ↥S, v i - a ∈ O i.val)
    (constant : ∀ b : K, (∀ y, b ∈ O y) → ∃ c : ℂ, algebraMap ℂ K c = b) (a f : K) :
    ∃ S : Finset Y, (∀ y ∉ S, (U y).compression.symbol a f = 0) ∧
      ∑ y ∈ S, (U y).compression.symbol a f = 0 := by
  classical
  let S := (poles a).toFinset ∪ (poles f).toFinset
  have marked (y) : y ∈ S ↔ a ∉ O y ∨ f ∉ O y := by simp [S]
  have reg (y) (hy : y ∉ S) : a ∈ O y ∧ f ∈ O y := by
    simpa only [marked,not_or,not_not] using hy
  obtain ⟨h,nz,onS,offS⟩ := polar_combination U a f S marked
  obtain ⟨n,cover⟩ := pole_cover U S h onS offS nz poles (approx S)
  refine ⟨S,fun y hy => (U y).symbol_regular a f (reg y hy).1 (reg y hy).2,?_⟩
  have sum := residue_sum_of_cover (selectedCoordinates U S) a f _
    (shiftedSpace_finite U S h nz constant n) cover
    (shiftedSpace_stable U S h n (fun y hy => (reg y hy).1))
    (shiftedSpace_stable U S h n (fun y hy => (reg y hy).2))
  rw [← Finset.sum_attach S (fun y => (U y).compression.symbol a f)]
  simp_rw [ResidueCoordinate.trace_differential]
  exact sum

end Ericksen.AppendixJ
