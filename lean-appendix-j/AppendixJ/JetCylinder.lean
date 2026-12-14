import AppendixJ.JetEvolution

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1300000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Only the four zero lower rows are omitted in the cylinder replay. -/
def seedIndex : Fin 52 → Fin 56 :=
  Fin.append ![0,3,4,6,7,8,10] (fun j : Fin 45 => Fin.natAdd 11 j)

theorem seed_exact : Function.Injective seedIndex ∧
    ∀ i : Fin 56, (∃ j, seedIndex j = i) ↔ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 9 := by
  unfold Function.Injective
  decide

def seeds (d : Fin 3 → ℂ) := rows d ∘ seedIndex

def commutators (d : Fin 3 → ℂ) (n : Fin 6) : P :=
  let z := (finProdFinEquiv (m := 3) (n := 2)).symm n
  defect d (left z.1) (right z.1) (tx z.2)

/-- Direction is the fast index. Differentiation takes place in the
ambient ring, and in particular does not freeze the mixing angle. -/
def derivatives {n : ℕ} (d : Fin 3 → ℂ) (g : Fin n → P) (j : Fin (n*3)) :=
  let z := (finProdFinEquiv (m := n) (n := 3)).symm j
  spatial d z.2 (g z.1)

def added (d : Fin 3 → ℂ) : Fin 162 → P :=
  Fin.append (commutators d) (derivatives d (seeds d))

def firstList (d : Fin 3 → ℂ) : Fin 214 → P :=
  Fin.append (seeds d) (added d)

def ambient (d : Fin 3 → ℂ) : Fin 700 → P :=
  Fin.append (firstList d) (derivatives d (added d))

theorem derivative_at {n : ℕ} (d : Fin 3 → ℂ) (g : Fin n → P) (i : Fin n) (j : Fin 3) :
    derivatives d g (finProdFinEquiv (i,j)) = spatial d j (g i) := by
  simp [derivatives]

theorem first_at (d : Fin 3 → ℂ) (i : Fin 52) (j : Fin 3) :
    ambient d (Fin.castAdd 486 (Fin.natAdd 52 (Fin.natAdd 6 (finProdFinEquiv (i,j))))) =
      spatial d j (seeds d i) := by
  rw [ambient,Fin.append_left,firstList,Fin.append_right,added,Fin.append_right,derivative_at]

theorem extra_at (d : Fin 3 → ℂ) (i : Fin 162) (j : Fin 3) :
    ambient d (Fin.natAdd 214 (finProdFinEquiv (i,j))) =
      spatial d j (ambient d (Fin.castAdd 486 (Fin.natAdd 52 i))) := by
  rw [ambient,Fin.append_right,derivative_at,Fin.append_left,firstList,Fin.append_right]

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem derivatives_needed {n : ℕ} (g : Fin n → P)
    (hg : ∀ j, g j ∈ F.relations) (i : Fin (n*3)) :
    derivatives F.d g i ∈ F.relations :=
  closed F _ (hg _)

theorem added_needed (j : Fin 162) : added F.d j ∈ F.relations := by
  induction j using @Fin.addCases 6 156
  · rw [added,Fin.append_left]
    exact defect_needed F _ _ _
  · rw [added,Fin.append_right]
    exact derivatives_needed F (seeds F.d) (fun _ => necessary F _) _

theorem first_needed (j : Fin 214) : firstList F.d j ∈ F.relations := by
  induction j using @Fin.addCases 52 162
  · rw [firstList,Fin.append_left]
    exact necessary F _
  · rw [firstList,Fin.append_right]
    exact added_needed F _

theorem ambient_needed (j : Fin 700) : ambient F.d j ∈ F.relations := by
  induction j using @Fin.addCases 214 486
  · rw [ambient,Fin.append_left]
    exact first_needed F _
  · rw [ambient,Fin.append_right]
    exact derivatives_needed F _ (added_needed F) _

end
end Ericksen.AppendixJ.Jet
