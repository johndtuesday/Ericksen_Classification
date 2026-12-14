import AppendixJ.CurveKoszul

set_option maxHeartbeats 3000000
namespace Ericksen.AppendixJ
open Matrix
variable {K : Type*} [Field K] [Algebra ℂ K]
variable {F : CurveFrame K} {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K}

def curveR (F : CurveFrame K) (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K)
    (i j k l : Fin 3) : K :=
  F.D i (Γ j l k) + F.h i * Γ j l k - (F.D j (Γ i l k) + F.h j * Γ i l k) +
  (Γ i * Γ j - Γ j * Γ i) l k - connectionAlong Γ (F.b i j) l k

/-- Exactly the six slots in SpatialFlat, in the same order. -/
def CurveSix (F : CurveFrame K) (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K) : Prop :=
  let R := curveR F Γ
  R 0 1 1 0 = 0 ∧ R 0 2 2 0 = 0 ∧ R 1 2 2 1 = 0 ∧
  R 0 1 2 0 = 0 ∧ R 0 1 2 1 = 0 ∧ R 0 2 1 2 = 0

theorem curve_first_pair (F : CurveFrame K) (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K)
    (i j k l) : curveR F Γ i j k l = -curveR F Γ j i k l := by
  have e : F.b i j = -F.b j i := funext (F.skew i j)
  simp only [curveR,e,connectionAlong,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,
    neg_apply,sub_apply]
  ring

omit [Algebra ℂ K] in
theorem skew_matrix_bracket {d : Fin 3 → K} {A B : Matrix (Fin 3) (Fin 3) K}
    (ha : RulerSkew d A) (hb : RulerSkew d B) : RulerSkew d (A*B-B*A) := by
  intro i j
  simp only [sub_apply,mul_apply,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro n _
  linear_combination B n j * ha i n - A n j * hb i n + B n i * ha j n - A n i * hb j n

theorem curve_last_pair {d : Fin 3 → ℂ}
    (sk : ∀ i, RulerSkew (fun n => algebraMap ℂ K (d n)) (Γ i))
    (F : CurveFrame K) (i j k l) :
    algebraMap ℂ K (d l)*curveR F Γ i j k l + algebraMap ℂ K (d k)*curveR F Γ i j l k = 0 := by
  have a := congrArg (F.D i) (sk j l k)
  have b := congrArg (F.D j) (sk i l k)
  simp [Derivation.leibniz] at a b
  have c := skew_matrix_bracket (sk i) (sk j) l k
  have g := connection_skew sk (F.b i j) l k
  unfold curveR
  linear_combination a + F.h i * sk j l k - b - F.h j * sk i l k + c - g

/-- The cyclic curvature identity follows from coframe Jacobi and
torsion, retaining all three derivatives of the scale. -/
theorem curve_bianchi (jac : FrameJacobi F)
    (tor : ∀ i j k, Γ i k j - Γ j k i = F.b i j k) (i j s k) :
    curveR F Γ i j s k + curveR F Γ j s i k - curveR F Γ i s j k = 0 := by
  have q := jac i j s k
  simp only [curveR,connectionAlong,Matrix.sum_apply,smul_apply,sub_apply,mul_apply,
    ← tor,map_sub,smul_eq_mul,Fin.sum_univ_three] at q ⊢
  linear_combination q

end Ericksen.AppendixJ
