import AppendixJ.FiniteTrace

set_option maxHeartbeats 1100000
namespace Ericksen.AppendixJ
open LinearMap Module
variable {V K : Type} [AddCommGroup V] [Module ℂ V] [Field K] [Algebra ℂ K]
local notation "E" => Module.End ℂ V

theorem FiniteImage.neg {W : Type} [AddCommGroup W] [Module ℂ W]
    {f : V →ₗ[ℂ] W} (h : FiniteImage f) : FiniteImage (-f) :=
  finiteImage_of_bound h (fun x => ⟨-x,map_neg _ _⟩)

theorem FiniteImage.add {W : Type} [AddCommGroup W] [Module ℂ W]
    {f g : V →ₗ[ℂ] W} (h : FiniteImage f) (k : FiniteImage g) : FiniteImage (f+g) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

theorem finiteImage_sum {W I : Type} [AddCommGroup W] [Module ℂ W]
    (s : Finset I) (f : I → V →ₗ[ℂ] W) (h : ∀ i, FiniteImage (f i)) :
    FiniteImage (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,FiniteImage,range_zero]
    exact Submodule.fg_bot
  | insert i s n ih => rw [Finset.sum_insert n]; exact (h i).add ih

noncomputable def traceBracket (f g : E) := finiteTrace V (f*g - g*f)

theorem traceBracket_flip (f g : E) : traceBracket g f = -traceBracket f g := by
  rw [traceBracket,traceBracket,← map_neg,neg_sub]

theorem traceBracket_change {f f' : E} (h : FiniteImage (f-f')) (g : E) :
    traceBracket f g = traceBracket f' g := by
  have e : finiteTrace V (g * (f-f')) = finiteTrace V ((f-f') * g) :=
    finiteTrace_cycle _ _ h
  rw [mul_sub,sub_mul,map_sub,map_sub] at e
  unfold traceBracket
  rw [map_sub,map_sub]
  linear_combination -e

theorem traceBracket_change_right {g g' : E} (h : FiniteImage (g-g')) (f : E) :
    traceBracket f g = traceBracket f g' := by
  rw [traceBracket_flip,traceBracket_change h,← traceBracket_flip]

/-- A linear compression of multiplication whose products agree with
multiplication up to finite rank. -/
structure Compression (K V : Type) [Field K] [Algebra ℂ K] [AddCommGroup V] [Module ℂ V] where
  T : K →ₗ[ℂ] Module.End ℂ V
  one : T 1 = 1
  defect : ∀ f g, FiniteImage (T (f*g) - T f * T g)

variable (C : Compression K V)

/-- The order of the commutator is chosen so that the inverse shift
followed by the shift contributes residue +1 to dt/t. -/
noncomputable def Compression.symbol (a f : K) := traceBracket (C.T a) (C.T f)

theorem Compression.finite_commutator (a f : K) :
    FiniteImage (C.T a * C.T f - C.T f * C.T a) := by
  have e := (C.defect f a).sub (C.defect a f)
  rwa [mul_comm f a,sub_sub_sub_cancel_left] at e

theorem Compression.product_rule (a f g : K) :
    C.symbol a (f*g) = C.symbol (a*f) g + C.symbol (a*g) f := by
  unfold Compression.symbol
  rw [traceBracket_change_right (C.defect f g),traceBracket_change (C.defect a f),
    mul_comm a g,traceBracket_change (C.defect g a)]
  unfold traceBracket
  rw [← map_add]
  congr 1
  noncomm_ring

theorem Compression.add_left (a b f : K) :
    C.symbol (a+b) f = C.symbol a f + C.symbol b f := by
  unfold Compression.symbol traceBracket
  rw [map_add,add_mul,mul_add,← map_add]
  congr 1
  abel

theorem Compression.add_right (a f g : K) :
    C.symbol a (f+g) = C.symbol a f + C.symbol a g := by
  unfold Compression.symbol traceBracket
  rw [map_add,add_mul,mul_add,← map_add]
  congr 1
  abel

theorem Compression.scalar_left (a f : K) (c : ℂ) :
    C.symbol (algebraMap ℂ K c * a) f = c * C.symbol a f := by
  unfold Compression.symbol traceBracket
  rw [← Algebra.smul_def,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul,smul_eq_mul]

theorem Compression.constant_right (a : K) (c : ℂ) : C.symbol a (algebraMap ℂ K c) = 0 := by
  have h : C.T (algebraMap ℂ K c) = c • (1 : E) := by
    rw [← C.one,← map_smul,Algebra.smul_def,mul_one]
  unfold Compression.symbol traceBracket
  rw [h,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_self,map_zero]

theorem Compression.exact (f : K) : C.symbol 1 f = 0 := by
  unfold Compression.symbol traceBracket
  rw [C.one,mul_one,one_mul,sub_self,map_zero]

theorem Compression.power_rule (a f : K) (n : ℕ) :
    C.symbol a (f^(n+1)) = (n+1 : ℂ) * C.symbol (a*f^n) f := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n+1),C.product_rule,ih,mul_assoc,← pow_succ',Nat.cast_succ]
    ring

theorem Compression.inverse_rule (a f : K) (nz : f ≠ 0) :
    C.symbol a f⁻¹ = - C.symbol (a * f⁻¹ * f⁻¹) f := by
  have e := C.product_rule (a*f⁻¹) f f⁻¹
  rw [mul_inv_cancel₀ nz,inv_mul_cancel_right₀ nz] at e
  have z : C.symbol (a*f⁻¹) 1 = 0 := by simpa using C.constant_right (a*f⁻¹) 1
  rw [z] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem Compression.higher_pole (t : K) (nz : t ≠ 0) (n : ℕ) :
    C.symbol (t⁻¹^(n+2)) t = 0 := by
  have e := C.power_rule 1 t⁻¹ n
  rw [C.exact,one_mul,C.inverse_rule _ _ nz,← pow_succ,← pow_succ] at e
  exact neg_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by
    rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n))

end Ericksen.AppendixJ
