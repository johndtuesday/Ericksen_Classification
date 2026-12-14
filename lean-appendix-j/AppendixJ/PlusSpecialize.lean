import AppendixJ.SweepSpecialize
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 2300000

/-- Finite combinations of fixed vectors with coefficients continuous
at the chosen angle. No topology on a polynomial ring is required. -/
inductive Family {R : Type} [AddCommGroup R] [Module ℂ R] (a : ℂ) : (ℂ → R) → Prop
  | fixed (v : R) : Family a (fun _ => v)
  | add {p q} : Family a p → Family a q → Family a (fun t => p t + q t)
  | scale {c : ℂ → ℂ} {p} : ContinuousAt c a → Family a p → Family a (fun t => c t • p t)

namespace Family
variable {R S : Type} [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
    {a : ℂ} {p q : ℂ → R}

theorem neg (h : Family a p) : Family a (fun t => -p t) := by
  simpa using scale (c := fun _ => -1) continuousAt_const h

theorem sub (h : Family a p) (k : Family a q) : Family a (fun t => p t - q t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem linear (h : Family a p) (f : R →ₗ[ℂ] S) :
    Family a (fun t => f (p t)) := by
  induction h with
  | fixed v => exact fixed _
  | add _ _ i j => simpa only [map_add] using i.add j
  | scale c _ i => simpa only [map_smul] using scale c i

theorem continuous (h : Family a p) (f : R →ₗ[ℂ] ℂ) :
    ContinuousAt (fun t => f (p t)) a := by
  induction h with
  | fixed => exact continuousAt_const
  | add _ _ i j => simpa only [map_add] using i.add j
  | scale c _ i => simpa only [map_smul,smul_eq_mul] using c.mul i

/-- Linear relations persist under specialization. The ambient vector
space can be infinite dimensional and the quotient can have nilpotents. -/
theorem specialize (h : Family a p) (U : Submodule ℂ R)
    (near : ∀ᶠ t in 𝓝[≠] a, p t ∈ U) : p a ∈ U := by
  by_contra bad
  obtain ⟨l,nz,zero⟩ := U.exists_dual_map_eq_bot_of_nmem bad inferInstance
  obtain ⟨t,mem,ne⟩ := (near.and (((h.continuous l).eventually_ne nz).filter_mono
    nhdsWithin_le_nhds)).exists
  have k : l (p t) ∈ U.map l := ⟨_,mem,rfl⟩
  rw [zero,Submodule.mem_bot] at k
  exact ne k

theorem pair {r : ℂ → S} (h : Family a p) (g : Family a r) :
    Family a (fun t => (p t,r t)) := by
  simpa using (h.linear (LinearMap.inl ℂ R S)).add (g.linear (LinearMap.inr ℂ R S))

end Family

namespace Family
variable {R : Type} [CommRing R] [Algebra ℂ R] {a : ℂ} {p q : ℂ → R}

theorem ideal (h : Family a p) (I : Ideal R)
    (near : ∀ᶠ t in 𝓝[≠] a, p t ∈ I) : p a ∈ I :=
  h.specialize (I.restrictScalars ℂ) near

theorem mul (h : Family a p) (g : Family a q) : Family a (fun t => p t * q t) := by
  induction h with
  | fixed r => exact g.linear (Algebra.lmul ℂ R r)
  | add _ _ i j => simpa only [add_mul] using i.add j
  | scale c _ i => simpa only [smul_mul_assoc] using scale c i

theorem pow (h : Family a p) (n : ℕ) : Family a (fun t => p t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fixed _
  | succ _ i => simpa only [pow_succ] using i.mul h

theorem scalar {ι : Type} {c : ℂ → ℂ} (h : ContinuousAt c a) :
    Family a (fun t => (C (c t) : MvPolynomial ι ℂ)) := by
  simpa only [Algebra.smul_def,algebraMap_eq,mul_one] using
    scale h (fixed (1 : MvPolynomial ι ℂ))

theorem substitute {ι κ : Type} {x : ℂ → ι → MvPolynomial κ ℂ}
    (hx : ∀ i, Family a (fun t => x t i)) (f : MvPolynomial ι ℂ) :
    Family a (fun t => bind₁ (x t) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [bind₁_C_right]; exact fixed _
  | add _ _ i j => simpa only [map_add] using i.add j
  | mul_X f i h => simpa only [map_mul,bind₁_X_right] using h.mul (hx i)

theorem bind {ι κ : Type} {x : ℂ → ι → MvPolynomial κ ℂ} {v : ℂ → MvPolynomial ι ℂ}
    (hx : ∀ i, Family a (fun t => x t i)) (h : Family a v) :
    Family a (fun t => bind₁ (x t) (v t)) := by
  induction h with
  | fixed f => exact substitute hx f
  | add _ _ i j => simpa only [map_add] using i.add j
  | scale c _ i => simpa only [map_smul] using scale c i

end Family
end
end Ericksen.AppendixJ.Plus
