import Ericksen.BracketTauVariation

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1400000
namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

private theorem sparse_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ} (b : Row n) :
    row b (0 : Fin n → M)=0 := by
  induction b with
  | nil => rfl
  | cons h b ih => obtain ⟨j,w⟩:=h; simp [row,ih]

private theorem central_nil (d : V) : centralK d (0 : Fin 6 → A)=0 := by
  have v (i : Fin 3) : centralVelocity (ratio d) (0 : Fin 6 → A) i=0 :=
    funext (fun _ => sparse_zero _)
  funext s; induction s using @Fin.addCases 81 18 <;> simp [centralK,v]

/-- The full determining field at a pure tau point. Only the six q slots
can move to first order. -/
theorem tau_determining_velocity (d : V) (t : Fin 2 → A) (i : Fin 3) :
    (fun j => aeval (tauPoint t) (circuit d (geometricRhs d) i j))=
      fibreBlocks 0 (tauQ (ratio d) t i) 0 := by
  have cut : tauPoint t ∘ into17=0 := by funext j; simp [tauPoint,into17]
  have le : (tauPoint t ∘ into17) ∘ into15=0 := by rw [cut]; rfl
  have re : (tauPoint t ∘ into17) ∘ qIndex=0 := by rw [cut]; rfl
  have K : fibreK d (tauPoint t)=0 := by funext j; rw [fibre_k_central _ _ le,re,central_nil]
  funext j; induction j using @Fin.addCases 15 2 with
  | left j =>
    simp only [circuit,Fin.append_left,fibre_low_correct,fibreBlocks]
    induction j using @Fin.addCases 9 6 with
    | left k => simpa only [fibreLow,Fin.append_left,spatialY] using congrFun (tau_lower_values d t i).1 k
    | right k => simpa only [fibreLow,Fin.append_right] using congrFun (tau_lower_values d t i).2 k
  | right j =>
    simp only [circuit,fibreBlocks,Fin.append_right,thirdSolve,fibre_eval_row,fibre_k_correct]
    exact (show row _ (fibreK d (tauPoint t))=0 by rw [K,sparse_zero])

/-- Bracket acceleration from the original spatial field at a pure tau point. -/
theorem tau_determining_acceleration (d : V) (t : Fin 2 → A) (i : Fin 3) :
    let v:=fibreBlocks 0 (tauQ (ratio d) t i) 0
    let u:=fun j => fibreJet (tauPoint t j) (v j)
    (fun j => (aeval u (circuit d (geometricRhs d) i (into17 (into15 j)))).snd)=
      centralVelocity (ratio d) (tauQ (ratio d) t i) i := by
  let v:=fibreBlocks 0 (tauQ (ratio d) t i) 0
  let u:=fun j => fibreJet (tauPoint t j) (v j)
  have br : (u ∘ into17) ∘ into15=0 := by funext j; simp [u,v,tauPoint,fibreBlocks,Function.comp_def,into17,into15]; rfl
  funext j
  change (aeval u (circuit d (geometricRhs d) i (into17 (into15 j)))).snd=_
  simp only [circuit,into17,Fin.append_left,fibre_low_correct,fibreLow,into15,Fin.append_left]
  rw [fibre_y_central _ _ br]
  simp [centralVelocity,(jet_row ..).2,u,v,fibreBlocks,fibreJet,qIndex,into17,Function.comp_def]

private theorem central_eval {R : Type*} [CommRing R] [Algebra ℝ R] (d : V) (x : Fin 17 → R)
    (h : (x ∘ into17) ∘ into15=0) (j : Fin 45) :
    aeval x (thirdDebt d (geometricRhs d) (thirdComplement j))=centralResidual d ((x ∘ into17) ∘ qIndex) j := by
  rw [fibre_debt_correct]
  simp only [fibreDebt,centralResidual,funext (fibre_k_central d x h)]

/-- Exact second ambient word on every complementary row at a pure tau
point. The bracket acceleration contributes its own first variation. -/
theorem tau_ambient_prolongation (d : V) (t : Fin 2 → A) (i : Fin 3) (j : Fin 45) :
    let q:=tauQ (ratio d) t i
    aeval (tauPoint t) (word (circuit d (geometricRhs d)) [i,i]
      (thirdDebt d (geometricRhs d) (thirdComplement j)))=
      2*centralResidual d q j+thirdProject (ratio d) (bracketTauK d (centralVelocity (ratio d) q i) t) j := by
  let q:=tauQ (ratio d) t i
  let v:=fibreBlocks 0 q 0
  let w:=centralVelocity (ratio d) q i
  let F:=circuit d (geometricRhs d)
  let P:=thirdDebt d (geometricRhs d) (thirdComplement j)
  let x:=tauPoint t
  let a:=fun j => (aeval (fun k => fibreJet (x k) (v k)) (F i j)).snd
  let aq:=fun k => a (into17 (qIndex k))
  let ac:=fibreBlocks 0 aq (fun k => a (tIndex k))
  let ab:=fibreBlocks w (0 : Fin 6 → A) (0 : Fin 2 → A)
  have vel : (fun j => aeval x (F i j))=v := tau_determining_velocity d t i
  have acc : (fun j => a (into17 (into15 j)))=w := tau_determining_acceleration d t i
  have split : a=fun k => ac k+ab k := by
    funext k; induction k using @Fin.addCases 15 2 with
    | right k => simp [ac,ab,fibreBlocks,tIndex]
    | left k =>
      induction k using @Fin.addCases 9 6 with
      | right k => simp [ac,ab,aq,fibreBlocks,into17,qIndex]
      | left k => simpa [ac,ab,fibreBlocks,into15,into17] using congrFun acc k
  let u:=fun k => secondFibreJet (x k) (v k) (ac k)
  have zeroB : (u ∘ into17) ∘ into15=0 := by
    funext k; simp [u,v,x,ac,tauPoint,fibreBlocks,into15,into17,Function.comp_def]; rfl
  have cutQ : (u ∘ into17) ∘ qIndex=fun k => secondFibreJet 0 (q k) (aq k) := by
    funext k; simp [u,x,v,ac,tauPoint,fibreBlocks,into17,qIndex,Function.comp_def]
  have cutB : (fun k => fibreJet (x k) (ab k))=bracketJet t w := by
    funext k; induction k using @Fin.addCases 15 2 with
    | right k => simp [x,ab,tauPoint,fibreBlocks,bracketJet]
    | left k => induction k using @Fin.addCases 9 6 <;> simp [x,ab,tauPoint,fibreBlocks,bracketJet] <;> rfl
  have deriv:=fibre_eval_second_act F i x P
  change aeval x (word F [i,i] P)=_
  dsimp only at deriv
  simp only [show ∀ k,aeval x (F i k)=v k from fun k => congrFun vel k] at deriv
  change aeval x (word F [i,i] P)=(aeval (fun k => secondFibreJet (x k) (v k) (a k)) P).snd.snd at deriv
  rw [deriv,split,fibre_second_acceleration,cutB]
  change (aeval u P).snd.snd+_=_
  dsimp only [P]
  rw [central_eval d u zeroB,cutQ,central_row_acceleration,bracket_tau_residual]

end
end Ericksen.Plane
