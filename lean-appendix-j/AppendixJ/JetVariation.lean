import AppendixJ.JetLinear
import AppendixJ.JetVanishing

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The unscaled column reconstructed at a spatially constant state.
Only the variations of Y, E, and the lower equations are differentiated
in the replay. J and N are the two blocks of the first derivative of R. -/
def column (d : Fin 3 → ℂ) (b : Fin 9 → ℂ) (k : Fin 17) : Fin 56 → ℂ :=
  let L := slope (point b 0 0) k
  let y := fun i => L ∘ labelJet d bx qx i
  let e := fun i => L ∘ second d bx qx tx i
  let JN := fun i j => diff (Fin.append b (0 : Fin 6 → ℂ))
    (Fin.append (y i) (e i)) (forcing d j)
  Fin.append (L ∘ lower (labelRatio d) (forceAt d bx qx) tx)
    (residual (labelRatio d) JN (transport b e))

variable {d : Fin 3 → ℂ} {b : Fin 9 → ℂ}

theorem variation (still : labelJet d b 0 = 0) (k : Fin 17) :
    slope (point b 0 0) k ∘ rows d = column d b k := by
  let x := point b (0 : Fin 6 → ℂ) (0 : Fin 2 → ℂ)
  let L := slope x k
  let E := second d bx qx tx
  have hb : aeval (R := ℂ) x ∘ bx = b := by funext i; simp [x,point,bx]
  have hq : aeval (R := ℂ) x ∘ qx = 0 := by funext i; simp [x,point,qx]
  obtain ⟨zy,ze⟩ := eval_velocities still
  have tr (i) : L ∘ transport bx E i = transport b (fun j => L ∘ E j) i := by
    rw [slope_transport x k bx E ze,hb]
  have up (i) : L ∘ top d bx qx E i = fun j =>
      diff (Fin.append b (0 : Fin 6 → ℂ))
        (Fin.append (L ∘ labelJet d bx qx i) (L ∘ E i)) (forcing d j) := by
    funext j
    rw [Function.comp_apply,slope_top x k d bx qx E i (zy i) (ze i),hb,hq]
  have eq : L ∘ residual (labelRatio d) (top d bx qx E) (transport bx E) =
      residual (labelRatio d) (fun i => L ∘ top d bx qx E i) (fun i => L ∘ transport bx E i) :=
    funext (map_residual L _ _ _)
  simp only [tr,up] at eq
  unfold rows
  simp only [tests,column]
  rw [map_join,eq]

def matrixAt (d : Fin 3 → ℂ) (x : Fin 17 → ℂ) : Matrix (Fin 56) (Fin 17) ℂ :=
  Matrix.of fun i k => eval x (pderiv k (rows d i))

theorem matrix_columns (still : labelJet d b 0 = 0) :
    matrixAt d (point b 0 0) = Matrix.of (fun i k => column d b k i) := by
  ext i k
  rw [matrixAt,Matrix.of_apply,Matrix.of_apply,← variation still,Function.comp_apply,slope_apply]

end
end Ericksen.AppendixJ.Jet
