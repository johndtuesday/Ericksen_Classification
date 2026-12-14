import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ

variable {J X K : Type} [Field K] [Algebra ℂ K] [DecidableEq J]

/-- A finite choice of readings and rational weights at each vertex.
The weights need be regular only on the corresponding chart. -/
structure VertexWeights (J X K : Type) [Field K] where
  support : J → Finset X
  w : J → X → K
  total : ∀ j, ∑ a ∈ support j, w j a = 1

variable (P : VertexWeights J X K)

/-- Successively replace a vertex by a finite average. -/
noncomputable def VertexWeights.eval (P : VertexWeights J X K) : List J → ((J → X) → K) → (J → X) → K
  | [], f, x => f x
  | i :: s, f, x => ∑ a ∈ P.support i, P.w i a * VertexWeights.eval P s f (Function.update x i a)

omit [Algebra ℂ K] in
theorem VertexWeights.eval_const (s : List J) (c : K) (x : J → X) :
    P.eval s (fun _ => c) x = c := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    simp only [VertexWeights.eval,ih,← Finset.sum_mul,P.total,one_mul]

omit [Algebra ℂ K] in
theorem VertexWeights.eval_add (s : List J) (f g : (J → X) → K) (x : J → X) :
    P.eval s (f+g) x = P.eval s f x + P.eval s g x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [VertexWeights.eval,ih,mul_add,Finset.sum_add_distrib]

theorem VertexWeights.eval_smul (s : List J) (f : (J → X) → K) (c : ℂ) (x : J → X) :
    P.eval s (c • f) x = c • P.eval s f x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [VertexWeights.eval,ih,mul_smul_comm,Finset.smul_sum]

noncomputable def VertexWeights.linear (s : List J) (x : J → X) :
    ((J → X) → K) →ₗ[ℂ] K where
  toFun f := P.eval s f x
  map_add' f g := P.eval_add s f g x
  map_smul' c f := P.eval_smul s f c x

def OmitsVertex (q : J) (f : (J → X) → K) : Prop :=
  ∀ x z, (∀ i, i ≠ q → x i = z i) → f x = f z

omit [Algebra ℂ K] in
theorem VertexWeights.eval_omits (s : List J) {q : J} {f : (J → X) → K}
    (omitQ : OmitsVertex q f) : OmitsVertex q (P.eval s f) := by
  induction s with
  | nil => exact omitQ
  | cons i s ih =>
    intro x z eq
    simp only [VertexWeights.eval]
    refine Finset.sum_congr rfl fun a _ => congrArg (P.w i a * ·) (ih _ _ ?_)
    intro j hj
    by_cases h : j = i
    · subst j
      simp
    · simp [h,eq j hj]

omit [Algebra ℂ K] in
/-- Sum out the missing argument before testing regularity. Its weights
need not extend to the intersection of the other charts. -/
theorem VertexWeights.drop (q : J) (s : List J) {f : (J → X) → K}
    (omitQ : OmitsVertex q f) (x : J → X) :
    P.eval (q :: s) f x = P.eval s f x := by
  have e (a : X) : P.eval s f (Function.update x q a) = P.eval s f x :=
    P.eval_omits s omitQ _ _ (fun _ h => Function.update_of_ne h _ _)
  simp only [VertexWeights.eval,e,← Finset.sum_mul,P.total,one_mul]

end Ericksen.AppendixJ
