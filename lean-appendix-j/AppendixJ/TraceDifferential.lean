import AppendixJ.SimplePoleTrace

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)

/-- Expand a regular f one coefficient at a time. The product rule
passes one power of the parameter to a at every step. -/
theorem ResidueCoordinate.trace_regular_factor (a f : K) (hf : f ∈ O) :
    U.compression.symbol a f = U.coefficient (a * U.D f) := by
  obtain ⟨n,h⟩ := U.clear a
  induction n generalizing a f with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [U.symbol_regular _ _ h hf,U.coefficient_regular _ (O.mul_mem h (U.preserves _ hf))]
  | succ n ih =>
    obtain ⟨b,e⟩ := U.split ⟨_,hf⟩
    change f = algebraMap ℂ K _ + (U.t : K) * (b : K) at e
    rw [pow_succ,mul_assoc,mul_comm (U.t : K)] at h
    rw [e,U.compression.add_right,U.compression.constant_right,zero_add,
      U.compression.product_rule,ih _ _ b.property h,U.trace_coordinate,map_add,U.D.map_algebraMap,
      zero_add,U.D.leibniz,U.normalized,smul_eq_mul,smul_eq_mul,mul_one,mul_add,
      ← mul_assoc,map_add]

/-- Local trace formula for a df, with arbitrary poles in either factor. -/
theorem ResidueCoordinate.trace_differential (a f : K) :
    U.compression.symbol a f = U.coefficient (a * U.D f) := by
  by_cases z : f = 0
  · exact U.trace_regular_factor _ _ (z.symm ▸ O.zero_mem)
  rcases U.localRing.dichotomy f z with h|h
  · exact U.trace_regular_factor _ _ h
  let g := f⁻¹
  have nz : g ≠ 0 := inv_ne_zero z
  have e : f = g⁻¹ := (inv_inv f).symm
  rw [e,U.compression.inverse_rule _ _ nz,U.trace_regular_factor _ _ h,
    U.D.leibniz_inv g,smul_eq_mul,← map_neg]
  congr 1
  ring

theorem ResidueCoordinate.trace_residue (δ : Derivation ℂ K K)
    (norm : δ (U.t : K) ≠ 0) (chain : ∀ f, δ f = δ (U.t : K) * U.D f) (a f : K) :
    U.compression.symbol a f = U.residue δ (a * δ f) := by
  rw [U.trace_differential,U.residue_apply,chain f,mul_left_comm,mul_div_cancel_left₀ _ norm]

end Ericksen.AppendixJ
