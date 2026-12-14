import AppendixJ.JetChain
import AppendixJ.JetRestore

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1700000
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
local notation "P" n => MvPolynomial (Fin n) ℂ

/-- The bracket term in a commutator, with either b or q differentiated. -/
def transport {n : ℕ} (b : Fin 9 → A) (V : Fin 3 → Fin n → A) (p : Fin 3) (k : Fin n) :=
  ∑ l, labelCoeff b (left p) (right p) l * V l k

theorem map_transport {n : ℕ} (L : A →ₐ[ℂ] B) (b : Fin 9 → A)
    (V : Fin 3 → Fin n → A) (p k) :
    L (transport b V p k) = transport (L ∘ b) (fun i => L ∘ V i) p k := by
  simp only [transport,map_sum,map_mul,map_coeff,Function.comp_apply]

/-- Evaluate R on b,q before solving for the derivatives of q. -/
def forceAt (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (a : Fin 27) :=
  let p := (pairAt a).1
  let k := (pairAt a).2
  let Y := labelJet d b q
  diff b (Y (left p)) (labelPart d X (labelIndex (right p) k)) -
    diff b (Y (right p)) (labelPart d X (labelIndex (left p) k)) -
    transport b Y p k

def forcing (d : Fin 3 → ℂ) : Fin 27 → P 15 :=
  forceAt d (fun i => X (Fin.castAdd 6 i)) (fun i => X (Fin.natAdd 9 i))

theorem eval_forcing (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (a : Fin 27) :
    aeval (Fin.append b q) (forcing d a) = forceAt d b q a := by
  let L := aeval (R := ℂ) (Fin.append b q)
  let x := fun i : Fin 9 => (X (Fin.castAdd 6 i) : P 15)
  let y := fun i : Fin 6 => (X (Fin.natAdd 9 i) : P 15)
  have xb : L ∘ x = b := by funext i; simp [L,x]
  have yq : L ∘ y = q := by funext i; simp [L,y]
  have Y (i) : L ∘ labelJet d x y i = labelJet d b q i := by
    funext k
    simp only [Function.comp_apply,map_jet,xb,yq]
  change L (forceAt d x y a) = _
  simp only [forceAt,map_sub,diff_map,map_transport,xb,Y]

variable (F : LabelFrame A)

/-- The actual second and third derivatives are witnesses for the
two successive linear systems in G.1.1. -/
def gradients (F : LabelFrame A) (i : Fin 3) := F.D i ∘ F.q

def hessians (F : LabelFrame A) (i j : Fin 3) := F.D i ∘ gradients F j

theorem jets : labelJet F.d F.b F.q = fun i => F.D i ∘ F.b := by
  funext i k
  exact (F.first i k).symm

theorem differentiate_jet (i j k) :
    F.D i (F.D j (F.b k)) = F.D i (labelPart F.d F.b (labelIndex j k)) +
      labelSymbol (labelRatio F.d) (labelIndex j k) (gradients F i) := by
  rw [F.first j k,labelJet,map_add]
  exact congrArg (_ + ·) (labelSymbol_linear (F.D i).toLinearMap _ F.q _)

theorem actual_forcing :
    forceAt F.d F.b F.q = curlRows (labelRatio F.d) (gradients F) := by
  funext a
  simp only [forceAt,jets,diff_chain,eval_part,curlRows,symbolCurl,transport,
    Function.comp_apply]
  rw [← F.bracket,differentiate_jet,differentiate_jet]
  abel

theorem lower_needed (i : Fin 11) :
    lower (labelRatio F.d) (forceAt F.d F.b F.q) (endRead (gradients F)) i = 0 := by
  rw [actual_forcing]
  exact lower_curl F.simple_ratio.1 F.simple_ratio.2 _ _

end
end Ericksen.AppendixJ.Jet
