import AppendixJ.InvariantQuotient
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Ericksen.AppendixJ
open Algebra MvPolynomial
set_option maxHeartbeats 1200000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {ι : Type} {D : ι → Derivation ℂ P P} {I Z : Ideal P}

def HasPuncture (I : Ideal P) : Prop := ∃ x ∈ zeroLocus I, x ≠ 0

theorem HasPuncture.restrict (h : HasPuncture Z) (le : I ≤ Z) : HasPuncture I := by
  obtain ⟨x,hx,nx⟩ := h
  exact ⟨x,fun f hf => hx f (le hf),nx⟩

/-- If the only possible closed point is the origin, every polynomial
on the reduced component equals its constant term. -/
theorem vertex_trdeg (prime : I.IsPrime) (empty : ¬ HasPuncture I) :
    trdeg ℂ (P ⧸ I) = 0 := by
  let c := Algebra.ofId ℂ (P ⧸ I)
  have surj : Function.Surjective c := by
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    refine ⟨eval 0 f,?_⟩
    rw [← show Ideal.Quotient.mkₐ ℂ I (C (eval 0 f)) = c (eval 0 f) from
      (Ideal.Quotient.mkₐ ℂ I).commutes _]
    apply sub_eq_zero.mp
    rw [← map_sub,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,
      ← prime.radical,← vanishingIdeal_zeroLocus_eq_radical]
    intro x hx
    have z : x = 0 := Classical.byContradiction fun ne => empty ⟨x,hx,ne⟩
    simp [z]
  exact le_zero_iff.mp ((trdeg_le_of_surjective c surj).trans_eq trdeg_eq_zero)

theorem positive_puncture (prime : I.IsPrime) (pos : 0 < trdeg ℂ (P ⧸ I)) :
    HasPuncture I := by
  by_contra no
  exact pos.ne' (vertex_trdeg prime no)

/-- Inclusion reverses on equations. We maximize among *all* stable ideals
meeting the puncture, so rank-drop ideals need not be prime or radical. -/
structure MinimalPuncture (D : ι → Derivation ℂ P P) (Z : Ideal P) : Prop where
  stable : PreservesEquations D Z
  meets : HasPuncture Z
  maximal : ∀ J : Ideal P, Z ≤ J → PreservesEquations D J → HasPuncture J → J = Z

theorem PreservesEquations.select (stable : PreservesEquations D I) (hit : HasPuncture I) :
    ∃ Z : Ideal P, I ≤ Z ∧ MinimalPuncture D Z := by
  let S : Set (Ideal P) := {J | I ≤ J ∧ PreservesEquations D J ∧ HasPuncture J}
  obtain ⟨Z,⟨le,h,x⟩,maxZ⟩ := wellFounded_gt.has_min S ⟨I,le_rfl,stable,hit⟩
  refine ⟨Z,le,h,x,?_⟩
  intro J sub stableJ hitJ
  exact (sub.eq_or_lt.resolve_right (maxZ J ⟨le.trans sub,stableJ,hitJ⟩)).symm

theorem HasPuncture.component (hit : HasPuncture Z) :
    ∃ J ∈ Z.minimalPrimes, HasPuncture J := by
  obtain ⟨x,hx,nx⟩ := hit
  have le : Z ≤ RingHom.ker (eval x) := fun f hf => RingHom.mem_ker.mpr (hx f hf)
  letI := RingHom.ker_isPrime (eval x : P →+* ℂ)
  obtain ⟨J,q,sub⟩ := Ideal.exists_minimalPrimes_le le
  exact ⟨J,q,x,fun _ h => RingHom.mem_ker.mp (sub h),nx⟩

theorem MinimalPuncture.prime (m : MinimalPuncture D Z) : Z.IsPrime := by
  obtain ⟨J,q,hit⟩ := m.meets.component
  exact m.maximal J q.1.2 (m.stable.component q) hit ▸ q.1.1

/-- An invariant ideal in the chosen coordinate ring that vanishes at
one nonvertex point must be zero. -/
theorem MinimalPuncture.vanishing (m : MinimalPuncture D Z) {J : Ideal (P ⧸ Z)}
    (inv : PreservesEquations m.stable.induced J) {x : Fin 17 → ℂ} (_hx : x ∈ zeroLocus Z)
    (nx : x ≠ 0) (van : ∀ f : P, Ideal.Quotient.mkₐ ℂ Z f ∈ J → eval x f = 0) : J = ⊥ := by
  have le : Z ≤ J.comap (Ideal.Quotient.mk Z) := by
    intro f hf
    change Ideal.Quotient.mk Z f ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact J.zero_mem
  have eq := m.maximal _ le (m.stable.preimage inv) ⟨x,van,nx⟩
  apply eq_bot_iff.mpr
  intro f hf
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show g ∈ Z by rw [← eq]; exact hf)

end Ericksen.AppendixJ
