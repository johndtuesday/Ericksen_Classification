import AppendixJ.HomogeneousRows
import AppendixJ.OrdinaryAngle
import Mathlib.Algebra.MvPolynomial.Monad

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Polynomial in
/-- A one-variable polynomial over a possibly nonreduced algebra vanishes
if it vanishes at all nearby nonzero complex parameters. Distinct scalar
parameters have unit difference, even in this coefficient ring. -/
theorem detect {B : Type} [CommRing B] (f : ℂ →+* B) (p : Polynomial B)
    (ev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p.eval (f t) = 0) : p = 0 := by
  nontriviality B
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨c,hc⟩ := ev.exists
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (f c) from hc)
    by_cases hz : q = 0
    · rw [hz,mul_zero]
    rw [(monic_X_sub_C _).natDegree_mul' hz,natDegree_X_sub_C] at h
    have avoid : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ c := by
      by_cases g : c = 0
      · subst c; exact self_mem_nhdsWithin
      exact (eventually_ne_nhds (Ne.symm g)).filter_mono nhdsWithin_le_nhds
    apply False.elim
    apply hz
    apply ih q.natDegree (by omega) q _ rfl
    filter_upwards [ev,avoid] with t ht hn
    rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,← map_sub] at ht
    exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map f).mul_right_eq_zero.mp ht

/-- Fix the longitudinal displacement, retaining every normal variable. -/
def freeze (t : ℂ) : P →ₐ[ℂ] P :=
  bind₁ fun i => if i = 0 then C t else X i

theorem freeze_X (t : ℂ) (i : Fin 17) :
    freeze t (X i) = if i = 0 then C t else X i := by
  rw [freeze,bind₁_X_right]

theorem freeze_C (t r : ℂ) : freeze t (C r) = C r := by
  simp [freeze]

def pack : P →+* Polynomial P :=
  eval₂Hom (Polynomial.C.comp C) (fun i => if i = 0 then Polynomial.X else Polynomial.C (X i))

theorem unpack (x : P) (p : P) :
    (pack p).eval x = bind₁ (fun i : Fin 17 => if i = 0 then x else X i) p := by
  have e : (Polynomial.evalRingHom x).comp pack =
      (bind₁ (fun i : Fin 17 => if i = 0 then x else X i)).toRingHom := by
    apply ringHom_ext
    · intro r; simp [pack]
    intro i
    by_cases h : i = 0 <;> simp [pack,h]
  exact DFunLike.congr_fun e p

/-- Test membership before setting the longitudinal coordinate to a scalar.
The ideal may have nilpotents and need not be prime. -/
theorem recover {I : Ideal P} {p : P}
    (test : ∀ᶠ t in 𝓝[≠] (0 : ℂ), freeze t p ∈ I) : p ∈ I := by
  let q := Ideal.Quotient.mk I
  have e : (pack p).map q = 0 := by
    apply detect (q.comp C)
    filter_upwards [test] with t ht
    rw [RingHom.comp_apply,Polynomial.eval_map,Polynomial.eval₂_at_apply,unpack]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have z := congrArg (Polynomial.eval (q (X 0))) e
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,unpack,Polynomial.eval_zero] at z
  have u : (fun i : Fin 17 => if i = 0 then (X 0 : P) else X i) = X := by
    funext i; split <;> simp_all only
  rw [u,bind₁_X_left,AlgHom.id_apply] at z
  exact Ideal.Quotient.eq_zero_iff_mem.mp z

end
end Ericksen.AppendixJ.Sweep
