import Ericksen.ResidualJetEvaluation
import Ericksen.WeightedCircuitCalculus

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Two independent first-order parameters give the mixed coefficient equal
to the second derivative, with no factorial in the acceleration slot. -/
def secondFibreJet (x v a : A) : FibreJet (FibreJet A) := fibreJet (fibreJet x v) (fibreJet v a)

/-- The ambient polynomial derivative evaluated at a state is exactly
the first-order velocity evaluation, over every real algebra. -/
theorem fibre_eval_act {n : ℕ} (F : Fields n) (i : Fin 3) (x : Fin n → A) (p : Poly n) :
    aeval x (act F i p)=(aeval (fun j => fibreJet (x j) (aeval x (F i j))) p).snd := by
  rw [circuit_act_push,fibre_jet_push]; rfl

private theorem jet_fst_snd {n : ℕ} (x v a : Fin n → A) (p : Poly n) :
    (aeval (fun j => secondFibreJet (x j) (v j) (a j)) p).snd.fst=
      (aeval (fun j => fibreJet (x j) (v j)) p).snd := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_add,op_smul_eq_smul,smul_eq_mul,
      TrivSqZeroExt.fst_mul,aeval_X,hp]
    have h := fibre_jet_value (fun j => fibreJet (x j) (v j)) (fun j => fibreJet (v j) (a j)) p
    change (aeval (fun j => secondFibreJet (x j) (v j) (a j)) p).fst=_ at h
    rw [h]; rfl

/-- The mixed coefficient changes by the first derivative in the
acceleration difference. This splits the two contributions before any
coordinate restriction and applies to every polynomial. -/
theorem fibre_second_acceleration {n : ℕ} (x v a b : Fin n → A) (p : Poly n) :
    (aeval (fun j => secondFibreJet (x j) (v j) (a j+b j)) p).snd.snd=
    (aeval (fun j => secondFibreJet (x j) (v j) (a j)) p).snd.snd+
    (aeval (fun j => fibreJet (x j) (b j)) p).snd := by
  have left (c : Fin n → A) :
      ∀ P : Poly n,(aeval (fun j => secondFibreJet (x j) (v j) (c j)) P).fst=
        aeval (fun j => fibreJet (x j) (v j)) P :=
    fibre_jet_value (fun j => fibreJet (x j) (v j)) (fun j => fibreJet (v j) (c j))
  induction p using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp only [map_add,TrivSqZeroExt.snd_add,hp,hq]; abel
  | mul_X p j hp =>
    simp only [map_mul,TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_add,op_smul_eq_smul,smul_eq_mul,
      aeval_X,jet_fst_snd,left,fibre_jet_value,hp]
    dsimp only [secondFibreJet,fibreJet,TrivSqZeroExt.snd,TrivSqZeroExt.fst]; ring

/-- At any state, twice applying a spatial derivation agrees with a
second jet whose acceleration is the derivative of the actual field. -/
theorem fibre_eval_second_act {n : ℕ} (F : Fields n) (i : Fin 3) (x : Fin n → A) (p : Poly n) :
    let v:=fun j => aeval x (F i j)
    let a:=fun j => (aeval (fun k => fibreJet (x k) (v k)) (F i j)).snd
    aeval x (word F [i,i] p)=(aeval (fun j => secondFibreJet (x j) (v j) (a j)) p).snd.snd := by
  dsimp only
  simp only [word,fibre_eval_act]
  apply congrArg (fun f : Fin n → FibreJet (FibreJet A) => (aeval f p).snd.snd)
  funext j; change fibreJet _ _=secondFibreJet _ _ _
  unfold secondFibreJet
  congr 1
  apply TrivSqZeroExt.ext
  · exact fibre_jet_value x _ (F i j)
  · rfl

end
end Ericksen.Plane
