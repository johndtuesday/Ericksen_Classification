import AppendixJ.BranchDeterminant

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {B K : Type} [CommRing B] [Field K] [Algebra B K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (P : Ideal B) (Y : Matrix (Fin m) (Fin m) K)

variable {R : Type} [CommRing R] [Algebra R B] [Module.Finite R B]
  [IsDedekindDomain B] [P.IsMaximal] (char : ∀ n : ℕ, 0 < n → (n : B) ∉ P)
  (D : B →+ (Fin m → K)) (leib : ∀ a b, D (a*b) = a • D b + b • D a)
  (base : ∀ r : R, D (algebraMap R B r) ∈ Submodule.span B (Set.range Y))
include char leib base

/-- The determinant of any integral tuple relative to the base volume
has pole order strictly less than the order of the base prime. -/
theorem branch_bound {f : B} (hf : f ∈ P) (nf : f ≠ 0)
    (df : D f ∈ Submodule.span B (Set.range Y)) (x : I → B) :
    ∃ a b : B, a ∉ P ∧ b ∈ P ∧
      (a*f) • (Matrix.of fun i => D (x i)).det = b • Y.det := by
  obtain ⟨t,ht,line,e,he,a,b,ha,hb,eq⟩ := branch_equation P hf nf
  obtain ⟨c,hc,rows⟩ := one_branch_row D leib _ base P char t ht line
    (Submodule.fg_span (Set.finite_range _))
  obtain ⟨u,hu,hw⟩ := parameter_in_prime D leib _ P eq ht (char e he) ha hb hc df rows
  exact branch_det P Y (D t) hf hu hc hw _ (fun i => rows (x i))

/-- Multiplication by any further integral coefficient preserves
vanishing above the base prime. -/
theorem branch_vanish {f : B} (hf : f ∈ P) (nf : f ≠ 0)
    (df : D f ∈ Submodule.span B (Set.range Y)) (x : I → B) (b : B)
    (vol : Y.det ≠ 0) :
    ∃ a c : B, a ∉ P ∧ c ∈ P ∧
      algebraMap B K a * (algebraMap B K f *
        (algebraMap B K b * ((Matrix.of fun i => D (x i)).det / Y.det))) = algebraMap B K c := by
  obtain ⟨a,c,ha,hc,eq⟩ := branch_bound P Y char D leib base hf nf df x
  rw [Algebra.smul_def,Algebra.smul_def,map_mul] at eq
  refine ⟨a,b*c,ha,P.mul_mem_left b hc,?_⟩
  rw [map_mul,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_eq_iff vol]
  linear_combination algebraMap B K b * eq

end Ericksen.AppendixJ
