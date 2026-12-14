import AppendixJ.InvariantData

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1500000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable (B : Matrix (Fin 17) (Fin 3) P) (S : Set P)

/-- Only the spatial fields are iterated. Scale invariance will follow
from the weights of the original equations. -/
noncomputable def spatialWord : List (Fin 3) → P → P
  | [], p => p
  | i :: w, p => stateDeriv B (some i) (spatialWord w p)

noncomputable def prolongation : Ideal P :=
  Ideal.span {q | ∃ p ∈ S, ∃ w : List (Fin 3), q = spatialWord B w p}

theorem word_equation {p : P} (hp : p ∈ S) (w : List (Fin 3)) :
    spatialWord B w p ∈ prolongation B S := Ideal.subset_span ⟨p,hp,w,rfl⟩

theorem seed_equation {p : P} (hp : p ∈ S) : p ∈ prolongation B S :=
  Ideal.subset_span ⟨p,hp,[],rfl⟩

/-- Least ideal closed under spatial differentiation that contains S. -/
theorem prolongation_le {J : Ideal P}
    (seed : ∀ p ∈ S, p ∈ J)
    (diff : ∀ i p, p ∈ J → stateDeriv B (some i) p ∈ J) : prolongation B S ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,w,rfl⟩
  induction w with
  | nil => exact seed p hp
  | cons i w ih => exact diff i _ ih

theorem spatialWord_weight (wt : ColumnWeights B) {p : P} {n : ℕ}
    (hp : IsWeightedHomogeneous cylinderWeight p n) (w : List (Fin 3)) :
    stateDeriv B none (spatialWord B w p) = ((n+w.length : ℕ) : ℂ) • spatialWord B w p := by
  induction w with
  | nil => exact stateDeriv_weight B hp
  | cons i w ih =>
    have e := DFunLike.congr_fun (stateDeriv_scale_bracket wt i) (spatialWord B w p)
    rw [Derivation.commutator_apply,ih,Derivation.map_smul] at e
    rw [spatialWord,List.length_cons,← Nat.add_assoc,Nat.cast_add,Nat.cast_one,
      add_smul,one_smul,add_comm]
    exact sub_eq_iff_eq_add.mp e

theorem prolongation_stable (wt : ColumnWeights B)
    (hom : ∀ p ∈ S, ∃ n, IsWeightedHomogeneous cylinderWeight p n) :
    PreservesEquations (stateDeriv B) (prolongation B S) := by
  intro j f hf
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨g,hg,w,rfl⟩ := hp
    cases j with
    | some i => exact word_equation B S hg (i :: w)
    | none =>
      obtain ⟨n,e⟩ := hom g hg
      rw [spatialWord_weight B wt e,Algebra.smul_def]
      exact (prolongation B S).mul_mem_left _ (word_equation B S hg w)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact (prolongation B S).add_mem a b
  | smul p q h ih =>
    change stateDeriv B j (p*q) ∈ _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (prolongation B S).add_mem ((prolongation B S).mul_mem_left p ih)
      ((prolongation B S).mul_mem_right _ h)

end Ericksen.AppendixJ
