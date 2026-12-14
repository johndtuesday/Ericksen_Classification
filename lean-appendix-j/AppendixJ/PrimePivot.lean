import AppendixJ.ProjectionReduction
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.AsSubring

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ

variable {T R : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
  [CommRing R]

theorem prime_power_unit (f : T) (hf : Prime f) (φ : T →+* R)
    (unit : ∀ a, ¬f ∣ a → IsUnit (φ a)) (x : T) (nx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : R, IsUnit u ∧ φ x = φ f ^ n * u := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nx rfl).elim
  | h₂ x hx => exact ⟨0,φ x,hx.map φ,by simp⟩
  | h₃ a p na hp ih =>
    obtain ⟨n,u,hu,h⟩ := ih na
    rw [map_mul,h]
    by_cases e : f ∣ p
    · obtain ⟨c,rfl⟩ := e
      have hc : IsUnit c := (hp.irreducible.isUnit_or_isUnit rfl).resolve_left hf.not_unit
      exact ⟨n+1,φ c * u,(hc.map φ).mul hu,by rw [map_mul,pow_succ]; ring⟩
    · exact ⟨n,φ p * u,(unit p e).mul hu,by ring⟩

theorem principal_from_powers (g : R)
    (fac : ∀ x : R, x ≠ 0 → ∃ n : ℕ, ∃ u : R, IsUnit u ∧ x = g^n * u) :
    IsPrincipalIdealRing R := by
  classical
  constructor
  intro L
  by_cases h : L = ⊥
  · subst L; infer_instance
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have powmem (y : R) (hy : y ∈ L) (ny : y ≠ 0) : ∃ n : ℕ, g^n ∈ L ∧ g^n ∣ y := by
    obtain ⟨n,u,hu,e⟩ := fac y ny
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    have a := L.mul_mem_right v hy
    rw [e,mul_assoc,hv,mul_one] at a
    exact ⟨n,a,u,e⟩
  have ex : ∃ n : ℕ, g^n ∈ L := by
    obtain ⟨n,a,_⟩ := powmem x hx nx
    exact ⟨n,a⟩
  refine ⟨g ^ Nat.find ex,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec ex))⟩
  intro y hy
  by_cases ny : y = 0
  · rw [ny]; exact zero_mem _
  obtain ⟨n,a,b⟩ := powmem y hy ny
  exact Ideal.mem_span_singleton.mpr (dvd_trans (pow_dvd_pow g (Nat.find_min' ex a)) b)

theorem prime_chart_pid (R : Type) [CommRing R] [Algebra T R]
    {f : T} (hf : Prime f) {P : Ideal T} [P.IsPrime] (e : P = Ideal.span {f})
    [IsLocalization.AtPrime R P] : IsPrincipalIdealRing R := by
  let φ := algebraMap T R
  have unit (x : T) (h : ¬f ∣ x) : IsUnit (φ x) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R P x).mpr
    change x ∉ P
    rw [e,Ideal.mem_span_singleton]; exact h
  apply principal_from_powers (φ f)
  intro x nx
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj P.primeCompl x
  change x * φ b = φ a at eq
  have ub := IsLocalization.map_units R b
  obtain ⟨c,hc⟩ := ub.exists_right_inv
  have dec : x = φ a * c := by rw [← eq,mul_assoc,hc,mul_one]
  have ne : a ≠ 0 := by intro z; rw [z,map_zero,zero_mul] at dec; exact nx dec
  obtain ⟨n,u,hu,h⟩ := prime_power_unit f hf φ unit a ne
  exact ⟨n,u*c,hu.mul (isUnit_of_mul_isUnit_right (hc.symm ▸ isUnit_one)),by rw [dec,h,mul_assoc]⟩

end Ericksen.AppendixJ
