import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic

namespace Ericksen.AppendixJ
variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Invariance is imposed on equations, before choosing any component. -/
def PreservesEquations (D : ι → Derivation K R R) (I : Ideal R) : Prop :=
  ∀ i, ∀ p ∈ I, D i p ∈ I

variable {I Q : Ideal R} {D : ι → Derivation K R R}

/-- The multiplier can be chosen outside the specified minimal prime.
Localizing there leaves just one prime above the extended ideal. -/
theorem component_multiplier (h : Q ∈ I.minimalPrimes) {x : R} (hx : x ∈ Q) :
    ∃ b ∉ Q, x * b ∈ I.radical := by
  letI := h.1.1
  have incl : Q.map (algebraMap R (Localization.AtPrime Q)) ≤
      (I.map (algebraMap _ _)).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq,le⟩
    obtain ⟨u,v⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ Q) ⟨q,le⟩).2
    rw [Ideal.map_le_iff_le_comap] at hq ⊢
    exact h.2 ⟨u,hq⟩ v
  obtain ⟨n,hn⟩ := incl (Ideal.mem_map_of_mem _ hx)
  rw [IsLocalization.mem_map_algebraMap_iff (M := Q.primeCompl)] at hn
  obtain ⟨⟨a,b⟩,hn⟩ := hn
  rw [← map_pow,← map_mul,IsLocalization.eq_iff_exists Q.primeCompl] at hn
  obtain ⟨t,ht⟩ := hn
  refine ⟨t * b,(t*b).2,n+1,?_⟩
  simp only at ht
  have e : (x * (t.1*b.1))^(n+1) = (t.1^n*b.1^n*x*t.1)*a := by
    rw [mul_assoc,← ht]
    ring
  rw [e]
  exact I.mul_mem_left _ a.2

variable [CharZero K]

/-- Characteristic zero permits cancellation of a positive exponent.
Induction applied to x D(x) then puts D(x) squared in the prime. -/
theorem PreservesEquations.power_in_prime (h : PreservesEquations D I)
    (q : Q.IsPrime) (le : I ≤ Q) (i : ι) (n : ℕ) {x : R} (hx : x^n ∈ I) :
    D i x ∈ Q := by
  induction n generalizing x with
  | zero => exact (q.ne_top ((Ideal.eq_top_iff_one _).mpr (le (by simpa using hx)))).elim
  | succ n ih =>
    have dx := h i _ hx
    rw [Derivation.leibniz_pow,Nat.add_sub_cancel,smul_eq_mul,← Nat.cast_smul_eq_nsmul K,
      Algebra.smul_def] at dx
    have unit : IsUnit (algebraMap K R (↑(n+1 : ℕ))) :=
      (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n : (↑(n+1 : ℕ) : K) ≠ 0)).map _
    have step : x^n * D i x ∈ I := by
      obtain ⟨u,hu⟩ := unit
      rw [← hu] at dx
      simpa using I.mul_mem_left (↑u⁻¹ : R) dx
    cases n with
    | zero => exact le (by simpa using step)
    | succ m =>
      have key : (x * D i x)^(m+1) ∈ I := by
        rw [mul_pow,pow_succ (D i x),mul_comm (D i x ^ m),← mul_assoc]
        exact I.mul_mem_right _ step
      have d := ih key
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at d
      have z := Q.mul_mem_right (D i (D i x)) (q.mem_of_pow_mem _ (le hx))
      have sq := (Q.add_mem_iff_right z).mp d
      exact (q.mem_or_mem sq).elim id id

theorem PreservesEquations.radical (h : PreservesEquations D I) :
    PreservesEquations D I.radical := by
  rintro i x ⟨n,hx⟩
  rw [Ideal.radical_eq_sInf]
  exact Ideal.mem_sInf.mpr fun _ e => h.power_in_prime e.2 e.1 i n hx

/-- Each irreducible component inherits every field, also for an ideal
whose original presentation has nilpotents. -/
theorem PreservesEquations.component (h : PreservesEquations D I)
    (q : Q ∈ I.minimalPrimes) : PreservesEquations D Q := by
  intro i x hx
  obtain ⟨b,hb,prod⟩ := component_multiplier q hx
  have step := q.1.1.radical_le_iff.mpr q.1.2 (h.radical i _ prod)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at step
  exact (q.1.1.mem_or_mem ((Q.add_mem_iff_right (Q.mul_mem_right _ hx)).mp step)).resolve_left hb

end Ericksen.AppendixJ
