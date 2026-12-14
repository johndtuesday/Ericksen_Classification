import Ericksen.ComplexBracketSlice
import Mathlib.Algebra.TrivSqZeroExt

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- A first jet records both the value and its specified direction in a
square-zero extension. Iterating the construction retains mixed derivatives. -/
abbrev FibreJet (A : Type*) := TrivSqZeroExt A A

/-- The second component is an independent velocity, including at a singular
state. The ambient direction is chosen before any slice restriction. -/
def fibreJet {A : Type*} (x v : A) : FibreJet A := (x,v)

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The first component of a polynomial evaluation is its ordinary value. -/
theorem fibre_jet_value {n : ℕ} (x v : Fin n → A) (P : Poly n) :
    (aeval (fun j => fibreJet (x j) (v j)) P).fst=aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp only [map_mul,TrivSqZeroExt.fst_mul,aeval_X,hp]; rfl

/-- The second component computes the ambient derivative by the exact
polynomial chain rule over any commutative real algebra. -/
theorem fibre_jet_direction {n : ℕ} (x v : Fin n → A) (P : Poly n) :
    (aeval (fun j => fibreJet (x j) (v j)) P).snd=∑ j,aeval x (pderiv j P)*v j := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p k hp =>
    classical
    simp only [map_mul,TrivSqZeroExt.snd_mul,fibre_jet_value,aeval_X,hp,Derivation.leibniz,
      smul_eq_mul,pderiv_X,Pi.single_apply,map_add,apply_ite,map_one,map_zero]
    simp [fibreJet,smul_eq_mul,op_smul_eq_smul,mul_add,add_mul,mul_ite,ite_mul,
      Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]

/-- Evaluation of the actual determining push is the directional jet of
the input polynomial with the reconstructed velocity. -/
theorem fibre_jet_push {n m : ℕ} (f : Fin n → Fin m) (x : Fin m → A) (v : Fin n → Poly m)
    (P : Poly n) : aeval x (Frame.push f P v)=
    (aeval (fun j => fibreJet (x (f j)) (aeval x (v j))) P).snd := by
  rw [fibre_jet_direction]
  simp [Frame.push,aeval_rename,Function.comp_def]

/-- A sparse row evaluated over a complex or jet algebra uses exactly
the same real coefficients and ordering as the original polynomial row. -/
theorem fibre_eval_row {n m : ℕ} (x : Fin n → A) (a : Frame.Row m) (p : Fin m → Poly n) :
    aeval x (Frame.row a p)=Frame.row a (fun j => aeval x (p j)) := by
  induction a with
  | nil => simp [Frame.row]
  | cons head tail ih => obtain ⟨j,w⟩:=head; simp [Frame.row,ih]

end
end Ericksen.Plane
