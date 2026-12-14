import AppendixJ.RadixGapFinal

import AppendixJ.SectionTests

namespace Ericksen.AppendixJ.Radix.Gap
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 26000

open Section

/-- Common zeros project into the three stated values. The reverse
implication is neither needed nor asserted. -/
theorem projection (h u : ℝ) (p : d0.read h u = 0) (q : d1.read h u = 0)
    (r : d2.read h u = 0) : h*(h-1)*(h-2) = 0 := by
  have z := reduce1 (reduce0 (pair01 p q) (pair12 q r)) (pair02 p r)
  simp only [last,Form.read,Nat.cast_one,Nat.cast_ofNat,mul_eq_zero,
    pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)] at z
  simpa only [mul_eq_zero] using z

theorem elimination (s u : ℝ) :
    EndpointElimination s u (denominators s u) := by
  intro fail
  exact projection ((s-1)/(u-1)) u (fail 0) (fail 1) (fail 2)

/-- The only endpoint inputs now concern the four cut systems. -/
structure Sections (s u : ℝ) : Prop where
  first : denominators s u 0 ≠ 0 → Relative s u 0 endpointFirst
  second : denominators s u 1 ≠ 0 → Relative s u 0 endpointSecond
  third : denominators s u 2 ≠ 0 → Relative s u 0 endpointThird
  gap : s = 2*u-1 → 17447*u-4688 ≠ 0 → Relative s u 0 endpointGap

theorem endpoint {s u : ℝ} (e : Sections s u) :
    Endpoint s u (denominators s u) :=
  ⟨elimination s u,e.first,e.second,e.third,e.gap⟩

theorem gap_only {s u : ℝ} (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    (z : ∀ i, denominators s u i = 0) : s = 2*u-1 :=
  endpoint_failure_gap s1 u1 su (elimination s u) z

end
end Ericksen.AppendixJ.Radix.Gap
