import AppendixJ.JetForcing
import AppendixJ.JetImage0
import AppendixJ.JetImage1
import AppendixJ.JetImage2

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 210000
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem residual_image {r : ℂ} (nr : r ≠ 0) (ng : r+1 ≠ 0)
    (W : Fin 3 → Fin 3 → Fin 6 → A) (i : Fin 45) :
    residual r (fun j => curlRows r (W j)) (skew W) i = 0 := by
  obtain ⟨⟨k,j⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 15)).surjective i
  fin_cases k
  · exact residual_image_0 nr ng W j
  · exact residual_image_1 nr ng W j
  · exact residual_image_2 nr ng W j

/-- Differentiate R before imposing any of its eleven compatibility
conditions. Only the b and q velocities enter this derivative. -/
def top (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A)
    (E : Fin 3 → Fin 6 → A) (i : Fin 3) (a : Fin 27) :=
  diff (Fin.append b q) (Fin.append (labelJet d b q i) (E i)) (forcing d a)

theorem top_map (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A)
    (E : Fin 3 → Fin 6 → A) (i : Fin 3) :
    L ∘ top d b q E i = top d (L ∘ b) (L ∘ q) (fun j => L ∘ E j) i := by
  have e : L ∘ labelJet d b q i = labelJet d (L ∘ b) (L ∘ q) i := funext (map_jet L d b q i)
  funext k
  simp only [Function.comp_apply,top,diff_map,map_join,e]

def second (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (t : Fin 2 → A) :=
  restore (labelRatio d) (forceAt d b q) t

theorem second_actual (F : LabelFrame A) :
    second F.d F.b F.q (endRead (gradients F)) = gradients F := by
  rw [second,actual_forcing,restore_curl F.simple_ratio.1 F.simple_ratio.2]

theorem top_actual (F : LabelFrame A) :
    top F.d F.b F.q (gradients F) = fun i => curlRows (labelRatio F.d) (hessians F i) := by
  funext i a
  rw [top,jets]
  change diff _ (Fin.append (F.D i ∘ F.b) (F.D i ∘ F.q)) _ = _
  rw [← map_join,diff_chain,eval_forcing,actual_forcing]
  exact map_curl (F.D i).toLinearMap _ _ _

theorem skew_actual (F : LabelFrame A) :
    transport F.b (gradients F) = skew (hessians F) := by
  funext i k
  exact (F.bracket (left i) (right i) (F.q k)).symm

/-- The eleven lower rows and the forty-five residuals, in the order
used at a Heisenberg state. Redundant rows are retained. -/
def tests (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (t : Fin 2 → A) : Fin 56 → A :=
  let E := second d b q t
  Fin.append (lower (labelRatio d) (forceAt d b q) t)
    (residual (labelRatio d) (top d b q E) (transport b E))

theorem tests_actual (F : LabelFrame A) (i : Fin 56) :
    tests F.d F.b F.q (endRead (gradients F)) i = 0 := by
  induction i using @Fin.addCases 11 45 with
  | left j => simpa only [tests,Fin.append_left] using lower_needed F j
  | right j =>
    simp only [tests,Fin.append_right,second_actual,top_actual,skew_actual]
    exact residual_image F.simple_ratio.1 F.simple_ratio.2 _ _

end
end Ericksen.AppendixJ.Jet
