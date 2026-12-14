import AppendixJ.PrimePivot

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ

variable {B : Type} [CommRing B] [IsDedekindDomain B]
  (P : Ideal B) [hP : P.IsMaximal]

/-- At P the ideal of x has positive order and a complementary factor
containing an element outside P. -/
theorem order_factor {x : B} (hx : x ∈ P) (nx : x ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ ∃ Q : Ideal B, P ⊔ Q = ⊤ ∧ Ideal.span {x} = P^e * Q := by
  classical
  obtain ⟨Q,hQ,h⟩ := Ideal.eq_prime_pow_mul_coprime (Ideal.span_singleton_eq_bot.not.mpr nx) P
  refine ⟨_,?_,Q,hQ,h⟩
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,pow_zero,one_mul] at h
  have le : Q ≤ P := h ▸ (Ideal.span_singleton_le_iff_mem P).mpr hx
  rw [sup_eq_left.mpr le] at hQ
  exact hP.ne_top hQ

omit [IsDedekindDomain B] in
theorem complement_unit {Q : Ideal B} (h : P ⊔ Q = ⊤) :
    ∃ c ∈ Q, c ∉ P ∧ 1-c ∈ P := by
  obtain ⟨a,ha,c,hc,eq⟩ := Submodule.mem_sup.mp (show (1 : B) ∈ P ⊔ Q by rw [h]; trivial)
  refine ⟨c,hc,fun hcp => ?_,by rw [← eq,add_sub_cancel_right]; exact ha⟩
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (eq ▸ P.add_mem ha hcp))

theorem branch_parameter (nz : P ≠ ⊥) :
    ∃ t ∈ P, ∃ Q : Ideal B, P ⊔ Q = ⊤ ∧ Ideal.span {t} = P * Q := by
  obtain ⟨t,ht,nt⟩ := P.exists_mem_pow_not_mem_pow_succ nz hP.ne_top 1
  rw [pow_one] at ht
  obtain ⟨e,he,Q,hQ,h⟩ := order_factor P ht (fun z => nt (z ▸ (P^(1+1)).zero_mem))
  have le : e ≤ 1 := by
    by_contra! lt
    apply nt
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [h]
    exact Ideal.mul_le_right.trans (Ideal.pow_le_pow_right lt)
  rw [show e = 1 by omega,pow_one] at h
  exact ⟨t,ht,Q,hQ,h⟩

/-- One parameter describes both the cotangent direction and the
ramification order, with all clearing factors outside P. -/
theorem branch_equation {f : B} (hf : f ∈ P) (nf : f ≠ 0) :
    ∃ t ∈ P, (∀ x ∈ P, ∃ r : B, x - r*t ∈ P*P) ∧
      ∃ e : ℕ, 0 < e ∧ ∃ a b : B, a ∉ P ∧ b ∉ P ∧ b*f = a*t^e := by
  have nz : P ≠ ⊥ := fun h => nf (show f ∈ (⊥ : Ideal B) from h ▸ hf)
  obtain ⟨t,ht,Q,hQ,eq⟩ := branch_parameter P nz
  obtain ⟨c,hc,nc,ic⟩ := complement_unit P hQ
  refine ⟨t,ht,?_,?_⟩
  · intro x hx
    have mem : x*c ∈ Ideal.span {t} := eq.symm ▸ Ideal.mul_mem_mul hx hc
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp mem
    refine ⟨r,?_⟩
    rw [mul_comm r,← hr]
    simpa [mul_sub] using Ideal.mul_mem_mul hx ic
  obtain ⟨e,he,H,hH,ef⟩ := order_factor P hf nf
  obtain ⟨d,hd,nd,_⟩ := complement_unit P hH
  have h1 : c^e*f ∈ Ideal.span {t^e} := by
    rw [← Ideal.span_singleton_pow,eq,mul_pow,mul_comm (c^e)]
    have mem : f ∈ P^e := (Ideal.span_singleton_le_iff_mem _).mp (ef.symm ▸ Ideal.mul_le_right)
    exact Ideal.mul_mem_mul mem (Ideal.pow_mem_pow hc _)
  have h2 : t^e*d ∈ Ideal.span {f} := by
    rw [ef]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht _) hd
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp h1
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h2
  have nce : c^e ∉ P := fun z => nc (hP.isPrime.mem_of_pow_mem e z)
  refine ⟨e,he,a,c^e,?_,nce,ha.trans (mul_comm _ _)⟩
  have prod : c^e*d = b*a := mul_right_cancel₀ nf (by
    calc
      c^e*d*f = c^e*f*d := by ring
      _ = t^e*d*a := by rw [ha]; ring
      _ = b*a*f := by rw [hb]; ring)
  intro ap
  exact (hP.isPrime.mem_or_mem (prod.symm ▸ P.mul_mem_left b ap)).elim nce nd

end Ericksen.AppendixJ
