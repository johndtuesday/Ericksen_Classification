import Mathlib.Algebra.MvPolynomial.Funext
import AppendixJ.SectionApproximation

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2200000

variable {n d : ℕ} {f g : Poly n}

/-- Read one coefficient along a line, with its origin at the cylinder
in translated coordinates. The parameter is a formal indeterminate. -/
def ray (y : Fin n → ℂ) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

def sample (d : ℕ) (y : Fin n → ℂ) (f : Poly n) := (ray y f).coeff d

theorem sample_add (d : ℕ) (y : Fin n → ℂ) (f g : Poly n) :
    sample d y (f+g) = sample d y f + sample d y g := by
  simp [sample]

theorem sample_sub (d : ℕ) (y : Fin n → ℂ) (f g : Poly n) :
    sample d y (f-g) = sample d y f - sample d y g := by
  simp [sample]

theorem sample_scale (d : ℕ) (y : Fin n → ℂ) (b : ℂ) (f : Poly n) :
    sample d y (C b*f) = b*sample d y f := by
  simp [sample,ray,Polynomial.coeff_C_mul]

theorem sample_X (d : ℕ) (y : Fin n → ℂ) (f : Poly n) (i : Fin n) :
    sample (d+1) y (f*X i) = y i * sample d y f := by
  simp only [sample,ray,map_mul,aeval_X,← mul_assoc,Polynomial.coeff_mul_X]
  rw [mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul]

theorem degree_zero (y : Fin n → ℂ) (f : Poly n) :
    sample 0 y f = eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C b => simp [sample,ray]
  | add p q hp hq => rw [sample_add,map_add,hp,hq]
  | mul_X p i _ => simp [sample,ray,← mul_assoc]

/-- Remove a single variable from a power of the maximal ideal.
The arbitrary polynomial coefficient is absorbed in the other factor. -/
theorem peel (P : Poly n → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ p ∈ vars n ^ d, ∀ i : Fin n, P (p*X i))
    (zero : P 0) (h : f ∈ vars n ^ (d+1)) : P f := by
  rw [pow_succ] at h
  refine Submodule.smul_induction_on (I := vars n ^ d) (N := vars n) (p := P) h ?_ add
  intro p hp q hq
  change P (p*q)
  unfold Section.vars at hq
  induction hq using Submodule.span_induction generalizing p with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact mul _ hp i
  | zero => simpa using zero
  | add x y _ _ hx hy => rw [mul_add]; exact add _ _ (hx _ hp) (hy _ hp)
  | smul r x _ hx =>
    rw [smul_eq_mul,← mul_assoc]
    exact hx _ (Ideal.mul_mem_right _ _ hp)

theorem invisible (h : f ∈ vars n ^ (d+1)) (y : Fin n → ℂ) :
    sample d y f = 0 := by
  induction d generalizing f with
  | zero =>
    rw [degree_zero]
    rw [pow_one] at h
    have l : vars n ≤ RingHom.ker (eval (0 : Fin n → ℂ)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simp
    exact RingHom.mem_ker.mp (l h)
  | succ d ih =>
    refine peel (d:=d+1) (fun p => sample (d+1) y p = 0) ?_ ?_ (by simp [sample]) h
    · intros; rw [sample_add]; simp_all
    · intro p hp i
      rw [sample_X,ih hp,mul_zero]

theorem at_origin (f : Poly n) : f - C (eval 0 f) ∈ vars n := by
  have h (i : Fin n) : (X i : Poly n) - 0 ∈ vars n := by
    rw [sub_zero]
    exact Ideal.subset_span (Set.mem_range_self _)
  have e : aeval (fun _ : Fin n => (0 : Poly n)) f = C (eval 0 f) := by
    induction f using MvPolynomial.induction_on with
    | C => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X => simp
  simpa only [aeval_X_left,AlgHom.id_apply,e] using
    polynomial_readings_congr (vars n) X (fun _ => 0) h f

/-- A homogeneous representative modulo the next power, recovered
from its values along all lines. No analytic series is used. -/
theorem leading (h : f ∈ vars n ^ d) :
    ∃ q : Poly n, q.IsHomogeneous d ∧ f-q ∈ vars n ^ (d+1) ∧
      ∀ y, eval y q = sample d y f := by
  induction d generalizing f with
  | zero =>
    refine ⟨C (eval 0 f),isHomogeneous_C _ _,by simpa using at_origin f,?_⟩
    intro y
    rw [eval_C,degree_zero]
  | succ d ih =>
    refine peel (d:=d) (fun p => ∃ q : Poly n, q.IsHomogeneous (d+1) ∧
      p-q ∈ vars n ^ (d+1+1) ∧ ∀ y, eval y q = sample (d+1) y p) ?_ ?_ ?_ h
    · rintro p t ⟨q,hq,eq,qq⟩ ⟨u,hu,eu,qu⟩
      refine ⟨q+u,hq.add hu,?_,fun y => ?_⟩
      · rw [add_sub_add_comm]; exact Ideal.add_mem _ eq eu
      · rw [map_add,sample_add,qq,qu]
    · intro p hp i
      obtain ⟨q,hq,eq,qq⟩ := ih hp
      refine ⟨q*X i,hq.mul (isHomogeneous_X _ _),?_,fun y => ?_⟩
      · rw [← sub_mul,pow_succ _ (d+1)]
        exact Ideal.mul_mem_mul eq (Ideal.subset_span (Set.mem_range_self _))
      · rw [map_mul,eval_X,qq,sample_X,mul_comm]
    · exact ⟨0,isHomogeneous_zero _ _ _,by simp,by simp [sample]⟩

theorem advance (h : f ∈ vars n ^ d) :
    f ∈ vars n ^ (d+1) ↔ ∀ y, sample d y f = 0 := by
  refine ⟨invisible,fun zero => ?_⟩
  obtain ⟨q,_,e,w⟩ := leading h
  have eq : q = 0 := MvPolynomial.funext fun y => by rw [w,zero,map_zero]
  simpa [eq] using e

end
end Ericksen.AppendixJ.Polar
