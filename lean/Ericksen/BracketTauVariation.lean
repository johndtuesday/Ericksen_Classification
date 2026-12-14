import Ericksen.CentralAcceleration

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Assemble the original three ordered blocks of the state. -/
def fibreBlocks {R : Type*} (b : Fin 9 → R) (q : Fin 6 → R) (t : Fin 2 → R) : Fin 17 → R :=
  Fin.append (Fin.append b q) t

/-- First jet at a pure tau state in a specified nine-coordinate bracket direction. -/
def bracketJet (t : Fin 2 → A) (v : Fin 9 → A) : Fin 17 → FibreJet A :=
  fibreBlocks (fun j => fibreJet 0 (v j)) 0 (fun j => fibreJet (t j) 0)

private theorem its_base (t : Fin 2 → A) (v : Fin 9 → A) :
    (fun j => (bracketJet t v j).fst)=tauPoint t := by
  funext j
  induction j using @Fin.addCases 15 2 with
  | right j => simp [bracketJet,fibreBlocks,tauPoint,fibreJet]
  | left j => induction j using @Fin.addCases 9 6 <;> simp [bracketJet,fibreBlocks,tauPoint,fibreJet]

private theorem x_proj (t : Fin 2 → A) (v : Fin 9 → A) :
    (fun j => (bracketJet t v (into17 (into15 j))).fst)=0 ∧
    (fun j => (bracketJet t v (into17 (into15 j))).snd)=v := by
  constructor <;> funext j <;> simp [bracketJet,fibreBlocks,into17,into15,fibreJet]

private theorem bracketJet_y (d : V) (t : Fin 2 → A) (v : Fin 9 → A) (i : Fin 3) :
    spatialY d (bracketJet t v) i=0 := by
  funext j; apply TrivSqZeroExt.ext
  · have pr : (fun k => ((bracketJet t v ∘ into17) k).fst)=tauPoint t ∘ into17 :=
      congrArg (fun u : Fin 17 → A => u ∘ into17) (its_base t v)
    have val:=fibre_jet_value (fun k => ((bracketJet t v ∘ into17) k).fst) (fun k => ((bracketJet t v ∘ into17) k).snd)
      (Ypoly d (geometricRhs d) (idx i j))
    change (aeval (bracketJet t v ∘ into17) (Ypoly d (geometricRhs d) (idx i j))).fst=_ at val
    rw [fibre_y_correct,pr,fibre_y_correct] at val
    exact val.trans (congrFun (tau_lower_values d t i).1 j)
  · change (fibreY d (bracketJet t v ∘ into17) (idx i j)).snd=0
    simp only [fibreY,fibre_first_diagonal,(first_pair_jet ..).2,TrivSqZeroExt.snd_add,(jet_row ..).2,Function.comp_apply,
      (x_proj ..).1,(x_proj ..).2,first_pair_zero_left,first_pair_zero_right,add_zero,zero_add]
    have h (k : Fin 6) : (bracketJet t v (into17 (qIndex k))).snd=0 := by simp [bracketJet,fibreBlocks,qIndex,into17]
    simp only [h]; change row _ (0 : Fin 6 → A)=0
    generalize nRow (ratio d) (idx i j)=b
    induction b with
    | nil => rfl
    | cons head tail ih => obtain ⟨j,w⟩:=head; simp [row,ih]

private theorem bracketJet_e (d : V) (t : Fin 2 → A) (v : Fin 9 → A) (i : Fin 3) (k : Fin 6) :
    (fibreE d (bracketJet t v) (idx i k)).fst=tauQ (ratio d) t i k := by
  have h:=fibre_jet_value (fun j => (bracketJet t v j).fst) (fun j => (bracketJet t v j).snd) (Epoly d (geometricRhs d) (idx i k))
  change (aeval (bracketJet t v) _).fst=_ at h
  rw [fibre_e_correct,its_base,fibre_e_correct] at h
  exact h.trans (congrFun (tau_lower_values d t i).2 k)

private theorem bracketJet_dy (d : V) (t : Fin 2 → A) (v : Fin 9 → A) (a m : Fin 3) :
    (fun j => (spatialDY d (bracketJet t v) a m j).fst)=centralVelocity (ratio d) (tauQ (ratio d) t a) m := by
  funext j
  simp only [spatialDY,TrivSqZeroExt.fst_add,(first_polar_jet ..).1,Function.comp_apply,(x_proj ..).1,
    first_polar_zero_left,zero_add,(jet_row ..).1,bracketJet_e,centralVelocity]

/-- The part of the 99 equations linear in brackets and linear in tau.
Both the differentiated R rows and the literal commutator rows contribute. -/
def bracketTauK (d : V) (v : Fin 9 → A) (t : Fin 2 → A) : Fin 99 → A :=
  Fin.append (fun s : Fin 81 =>
    let ap:=unpack (m:=3) (n:=27) s
    let pk:=unpack (m:=3) (n:=9) ap.2
    let Y:=centralVelocity (ratio d) (tauQ (ratio d) t ap.1)
    firstPolar d v (Y (lo pk.1)) (idx (hi pk.1) pk.2)-
      firstPolar d v (Y (hi pk.1)) (idx (lo pk.1) pk.2)-
        ∑ m : Fin 3,v (idx pk.1 m)*Y m pk.2)
    (fun s : Fin 18 => let pk:=unpack (m:=3) (n:=6) s
      ∑ m : Fin 3,v (idx pk.1 m)*tauQ (ratio d) t m pk.2)

/-- Differentiate before restricting: at a pure tau point this is the
complete linear variation in an arbitrary bracket direction. -/
theorem bracket_tau_variation (d : V) (t : Fin 2 → A) (v : Fin 9 → A) (s : Fin 99) :
    (fibreK d (bracketJet t v) s).snd=bracketTauK d v t s := by
  induction s using @Fin.addCases 81 18 with
  | left s =>
    obtain ⟨⟨a,pk⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=27)).surjective s
    obtain ⟨⟨p,k⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=9)).surjective pk
    change (fibreK d (bracketJet t v) (Fin.castAdd 18 (idx a (idx p k : Fin 27) : Fin 81))).snd=bracketTauK d v t (Fin.castAdd 18 (idx a (idx p k : Fin 27) : Fin 81))
    rw [third_upper_polar]
    simp only [bracketTauK,Fin.append_left,unpack_idx,bracketJet_y,first_polar_zero_left,zero_add,Pi.zero_apply,zero_mul,
      TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sum,(first_polar_jet ..).2,Function.comp_apply,
      (x_proj ..).1,(x_proj ..).2,first_polar_zero_left,add_zero,bracketJet_dy,
      TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul]
    congr 1; apply Finset.sum_congr rfl; intro m _
    have x0:=congrFun (x_proj t v).1 (idx p m)
    have vx:=congrFun (x_proj t v).2 (idx p m)
    have yv:=congrFun (bracketJet_dy d t v a m) k
    change (bracketJet t v _).fst*_+_* (bracketJet t v _).snd=_
    rw [show (bracketJet t v (into17 (into15 (idx p m)))).fst=0 from x0,
      show (bracketJet t v (into17 (into15 (idx p m)))).snd=v (idx p m) from vx]
    simpa [mul_comm] using congrArg (fun z => v (idx p m)*z) yv
  | right s =>
    simp only [fibreK,bracketTauK,Fin.append_right,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
      op_smul_eq_smul,smul_eq_mul,bracketJet_e]
    apply Finset.sum_congr rfl; intro m _
    simp [bracketJet,fibreBlocks,into15,into17,fibreJet,mul_comm]

/-- Exact residual reading of the linear bracket variation. -/
theorem bracket_tau_residual (d : V) (t : Fin 2 → A) (v : Fin 9 → A) (j : Fin 45) :
    (aeval (bracketJet t v) (thirdDebt d (geometricRhs d) (thirdComplement j))).snd=
      thirdProject (ratio d) (bracketTauK d v t) j := by
  rw [fibre_debt_correct]
  let L : FibreJet A →ₗ[ℝ] A := ⟨⟨TrivSqZeroExt.snd,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  change L (thirdProject _ _ j)=_
  rw [third_project_map]
  congr 1; exact funext (bracket_tau_variation d t v)

end
end Ericksen.Plane
