import AppendixJ.TraceIncidence
import AppendixJ.GridGrowth

namespace Ericksen.AppendixJ
set_option maxHeartbeats 1100000
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}

/-- A homogeneous linear system in a scalar and a row of three
unknowns. Only its scalar projection will be counted. -/
structure TwistSystem (K : Type) [Field K] where
  holds : K → (Fin 3 → K) → Prop
  zero : holds 0 0
  add : ∀ {s t x y}, holds s x → holds t y → holds (s+t) (x+y)
  scale : ∀ (c) {t x}, holds t x → holds (c*t) (c • x)

section ScalarProjection

variable (L : TwistSystem K) (S : Submodule ℂ K)

noncomputable def TwistSystem.lifts : Submodule ℂ K where
  carrier := {t | ∃ x, (∀ i, x i ∈ S) ∧ L.holds t x}
  zero_mem' := ⟨0,fun _ => S.zero_mem,L.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,h⟩ ⟨y,hy,g⟩
    exact ⟨x+y,fun i => S.add_mem (hx i) (hy i),L.add h g⟩
  smul_mem' := by
    rintro c t ⟨x,hx,h⟩
    rw [Algebra.smul_def]
    refine ⟨algebraMap ℂ K c • x,?_,L.scale _ h⟩
    intro i
    change algebraMap ℂ K c * x i ∈ S
    rw [← Algebra.smul_def]
    exact S.smul_mem c (hx i)

theorem TwistSystem.lifts_mul (D : Submodule ℂ K) : L.lifts S * D ≤ L.lifts (S * D) := by
  refine Submodule.mul_le.mpr ?_
  rintro s ⟨x,hx,eq⟩ t ht
  rw [mul_comm s t]
  refine ⟨t • x,?_,L.scale _ eq⟩
  intro i
  change t * x i ∈ S * D
  rw [mul_comm t]
  exact Submodule.mul_mem_mul (hx i) ht

end ScalarProjection

variable (G : GenericSlice K Z)

theorem gradeImage_product {n m : ℕ} {a b : K} (ha : a ∈ gradeImage G n)
    (hb : b ∈ gradeImage G m) : a*b ∈ gradeImage G (n+m) := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  have h : IsWeightedHomogeneous cylinderWeight p n := hp
  simpa only [AlgHom.toLinearMap_apply,map_mul] using gradeImage_mem G
    (h.mul (show IsWeightedHomogeneous cylinderWeight q m from hq))

theorem gradeImage_raise {n m : ℕ} (le : n ≤ m) : gradeImage G n ≤ gradeImage G m := by
  intro a ha
  simpa [Nat.add_sub_of_le le] using gradeImage_product G ha (gradeImage_one G (m-n))

theorem gradeImage_pivot (y : ProjectiveReading Z) (k : ℕ) :
    G.φ (X y.q)^k ∈ gradeImage G k := by
  rw [← map_pow]
  apply gradeImage_mem
  simpa [y.slice.weight] using (isWeightedHomogeneous_X ℂ cylinderWeight y.q).pow k

end Ericksen.AppendixJ
