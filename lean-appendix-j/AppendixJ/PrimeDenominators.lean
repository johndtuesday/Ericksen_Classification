import AppendixJ.TargetDenominators

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {E : Type} [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {t : Fin m → E}

variable [Algebra ℂ E] (T : Subalgebra ℂ E)

/-- Cancel a prime even at a repeated factor of the original
denominator. The auxiliary multiplier is a unit at that prime. -/
theorem cancel_prime_factor {f a : T} (hf : Prime f) (ha : ¬ f ∣ a)
    (u : E) (hu : (f : E)*u ∈ T) (hv : (a : E)*u ∈ T) : u ∈ T := by
  let b : T := ⟨_,hu⟩
  let c : T := ⟨_,hv⟩
  have eq : a*b = f*c := Subtype.ext (mul_left_comm (a : E) (f : E) u)
  obtain ⟨r,hr⟩ := (hf.dvd_or_dvd (show f ∣ a*b from ⟨c,eq⟩)).resolve_left ha
  have nz : (f : E) ≠ 0 := fun h => hf.ne_zero (Subtype.ext h)
  have er : u = (r : E) :=
    mul_left_cancel₀ nz (show (f : E)*u = (f : E)*r from congrArg Subtype.val hr)
  exact er.symm ▸ r.property

/-- The finite list depends on d alone. The same list therefore works
for every trace pairing with denominator dividing d. -/
theorem denominator_places [UniqueFactorizationMonoid T] (d : T) (nd : d ≠ 0) :
    ∃ bad : Finset T, (∀ f ∈ bad, Prime f ∧ f ∣ d) ∧
      ∀ u : E, (d : E)*u ∈ T →
        (∀ f ∈ bad, ∃ a : T, ¬ f ∣ a ∧ (a : E)*u ∈ T) → u ∈ T := by
  classical
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nd rfl).elim
  | h₂ x hx =>
    refine ⟨∅,by simp,fun u hu _ => ?_⟩
    obtain ⟨y,e⟩ := hx.exists_right_inv
    have prod : (y : E) * x = 1 := congrArg Subtype.val ((mul_comm y x).trans e)
    have h := T.mul_mem y.property hu
    rwa [← mul_assoc,prod,one_mul] at h
  | h₃ b f nb hf ih =>
    obtain ⟨bad,hbad,loc⟩ := ih nb
    refine ⟨insert f bad,?_,fun u hu pass => ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | h
      · exact ⟨hf,dvd_mul_right _ _⟩
      exact ⟨(hbad g h).1,dvd_mul_of_dvd_right (hbad g h).2 _⟩
    obtain ⟨a,ha,hau⟩ := pass f (by simp)
    have hbu : (b : E)*u ∈ T := by
      apply cancel_prime_factor T hf ha
      · rwa [Subalgebra.coe_mul,mul_assoc] at hu
      · rw [mul_left_comm]
        exact T.mul_mem b.property hau
    exact loc u hbu (fun g hg => pass g (Finset.mem_insert_of_mem hg))

end Ericksen.AppendixJ
