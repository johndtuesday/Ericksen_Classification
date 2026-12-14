import AppendixJ.OneBranchRow

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Polynomial
variable {R B V : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup V] [Module B V]

variable (D : B →+ V) (leib : ∀ a b, D (a*b) = a • D b + b • D a)
include leib

theorem parameter_power_rule (t : B) (e : ℕ) : t • D (t^e) = ((e : B)*t^e) • D t := by
  induction e with
  | zero =>
    have h := leib 1 1
    rw [one_mul,one_smul] at h
    have z := (add_eq_left.mp h.symm)
    rw [pow_zero,z,smul_zero,Nat.cast_zero,zero_mul,zero_smul]
  | succ n ih =>
    rw [pow_succ,leib,smul_add,smul_comm t (t^n),ih,Nat.cast_succ]
    module

theorem log_branch_rule {a b f t : B} {e : ℕ} (eq : b*f = a*t^e) :
    t • (b • D f + f • D b) - t • (t^e • D a) = ((e : B)*(b*f)) • D t := by
  rw [← leib,eq,leib,smul_add,add_sub_cancel_right,smul_comm t a,parameter_power_rule D leib]
  module

omit leib in
theorem log_branch_clear {a b f t : B} {e : ℕ} (eq : b*f = a*t^e)
    (dh : t • (b • D f + f • D b) - t • (t^e • D a) = ((e : B)*(b*f)) • D t)
    (c r s : B) :
    (((e : B)*b*c*a + t*(b*r-a*s))*f) • D t =
      t • a • ((c*b) • D f + f • (c • D b - s • D t) - t^e • (c • D a - r • D t)) := by
  have h : a*t^e = b*f := eq.symm
  calc
    _ = a • c • (((e : B)*(b*f)) • D t) + t • (((b*f)*r - f*a*s) • D t) := by module
    _ = _ := by
      rw [← dh,h.symm]
      module

variable (N : Submodule B V) (P : Ideal B) [hP : P.IsPrime]

/-- Multiplying by the base prime puts the extra differential into
the prime times the target rows after one more unit is cleared. -/
theorem parameter_in_prime {f t a b c : B} {e : ℕ} (eq : b*f = a*t^e)
    (ht : t ∈ P) (he : (e : B) ∉ P) (ha : a ∉ P) (hb : b ∉ P) (hc : c ∉ P)
    (df : D f ∈ N) (rows : ∀ x, ∃ r : B, c • D x - r • D t ∈ N) :
    ∃ u : B, u ∉ P ∧ (u*f) • D t ∈ P • N := by
  obtain ⟨r,hr⟩ := rows a
  obtain ⟨s,hs⟩ := rows b
  refine ⟨(e : B)*b*c*a + t*(b*r-a*s),?_,?_⟩
  · intro h
    have bad := P.sub_mem h (P.mul_mem_right (b*r-a*s) ht)
    rw [add_sub_cancel_right] at bad
    exact (hP.mem_or_mem ((hP.mem_or_mem ((hP.mem_or_mem bad).resolve_right ha)).resolve_right hc)).elim he hb
  · rw [log_branch_clear D eq (log_branch_rule D leib eq) c r s]
    exact Submodule.smul_mem_smul ht
      (N.smul_mem a (N.sub_mem (N.add_mem (N.smul_mem _ df) (N.smul_mem _ hs)) (N.smul_mem _ hr)))

end Ericksen.AppendixJ
