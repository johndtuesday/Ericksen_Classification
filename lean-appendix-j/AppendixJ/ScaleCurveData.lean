import AppendixJ.ScaleTangent

namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Q Y : Type*} [Field K] [Algebra ℂ K] [CommRing Q] [Algebra ℂ Q]
variable {m : ℕ} {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} {φ : P →ₐ[ℂ] K}
variable {G : ChartImmersion Z B φ.toRingHom A h} {S : ScaleAtlas K Y m}

/-- Only scalar curve data and the chart identifications remain. The
spatial derivations, their bracket identities, and the moving coframe
will be obtained from the polynomial action on the component. -/
structure ScaleCurveData (S : ScaleAtlas K Y m) (G : ChartImmersion Z B φ.toRingHom A h) where
  T : CurveTangent G
  orders : CurveOrders K Y
  places : ScalePlaces orders S
  f : Y → K
  coordinate : ∀ y l, S.M y l T.t = T.δ (f y)
  change : ∀ y, S.g y T.t = T.δ (S.σ y) / S.σ y
  residues : ScalarResidues orders T.δ f
  readings : ∀ y (n : Fin 17), n.val < 9 → S.σ y * φ (X n) ∈ S.O y

theorem scale_regular_bracket (C : ScaleCurveData S G) (y : Y) (i j k : Fin 3) :
    S.σ y * φ (bracketRow X i j k) ∈ C.orders.regular y := by
  rw [← C.places.rings]
  have neg (n : Fin 17) (hn : n.val < 9) : S.σ y * φ (-X n) ∈ S.O y := by
    rw [map_neg,mul_neg]
    exact (S.O y).neg_mem (C.readings y n hn)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [bracketRow,Fin.reduceFinMk,Fin.isValue,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two] <;>
    first | apply C.readings; decide | apply neg; decide | simp [(S.O y).zero_mem]

variable {π : P →ₐ[ℂ] Q} {χ : Q →ₐ[ℂ] K} {D : Fin 3 → Derivation ℂ Q Q}
variable {E : Derivation ℂ Q Q}

theorem curve_of_chart_action (one : m = 1) (C : ScaleCurveData S G)
    (H : ChartAction π χ D E B φ) :
    ∃ F : CurveRealization S A h, BracketReadings B φ F.F := by
  have unique (l : Fin m) : l = C.T.t := Fin.ext (by have := C.T.t.isLt; omega)
  let dif : CurveDifferential S A (tangentFrame one C.T H) :=
    { t := C.T.t
      δ := C.T.δ
      f := C.f
      spatial := fun _ _ => rfl
      coordinate := by
        intro y l i
        change (S.M y * A) l i = A C.T.t i * C.T.δ (C.f y)
        rw [Matrix.mul_apply,Fintype.sum_eq_single C.T.t (fun k ne => (ne (unique k)).elim),
          C.coordinate,mul_comm]
      change := by
        intro y i
        change (S.g y ᵥ* A) i = A C.T.t i * C.T.δ (S.σ y) / S.σ y
        rw [vecMul,dotProduct,Fintype.sum_eq_single C.T.t (fun k ne => (ne (unique k)).elim),
          C.change]
        simp only [Matrix.col,div_mul_eq_mul_div,mul_div_assoc,mul_comm] }
  exact ⟨⟨C.orders,C.places,tangentFrame one C.T H,rfl,dif,C.residues,scale_regular_bracket C⟩,
    tangent_readings one C.T H⟩

end Ericksen.AppendixJ
