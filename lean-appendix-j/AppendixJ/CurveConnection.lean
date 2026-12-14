import AppendixJ.CurveForms
import AppendixJ.CurveObstruction

set_option maxHeartbeats 2700000
namespace Ericksen.AppendixJ
open Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Torsion and flatness in the rational scale chart. Entries of Γ
have weight one. The h terms are the derivatives of the scale. -/
structure CurveConnection (F : CurveFrame K) (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K) : Prop where
  torsion : ∀ i j k, Γ i k j - Γ j k i = F.b i j k
  flat : ∀ i j a b, F.D i (Γ j a b) + F.h i * Γ j a b -
    (F.D j (Γ i a b) + F.h j * Γ i a b) +
    (Γ i * Γ j - Γ j * Γ i) a b = connectionAlong Γ (F.b i j) a b

variable {F : CurveFrame K} {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K}
variable {v p μ : Fin 3 → K}

/-- First identity of (C5) in components. -/
theorem transport_vector (conn : CurveConnection F Γ)
    (trans : ∀ i, frameDerivative F i v = μ i • v) (i k : Fin 3) :
    F.D i (v k) + (Γ i *ᵥ v) k = μ i * v k + connectionAlong Γ v k i := by
  have h := congrFun (trans i) k
  simp only [frameDerivative,← conn.torsion,connectionAlong,Matrix.sum_apply,
    smul_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_three] at h ⊢
  linear_combination h

/-- Second identity of (C5). Differentiation is applied to the
moving kernel generator as well as to each connection coefficient. -/
theorem transport_angular (conn : CurveConnection F Γ)
    (kill : VerticalTriple F v 0) (trans : ∀ i, frameDerivative F i v = μ i • v)
    (i a b : Fin 3) :
    F.D i (connectionAlong Γ v a b) + F.h i * connectionAlong Γ v a b +
    (Γ i * connectionAlong Γ v - connectionAlong Γ v * Γ i) a b =
    μ i * connectionAlong Γ v a b := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => congrArg (fun z => v j*z) (conn.flat i j a b))
  have g := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => congrArg (fun z : Fin 3 → K => z j * Γ j a b) (trans i))
  have base := kill.base (Γ i a b)
  have wt := kill.scale
  simp only [connectionAlong,frameDerivative,Matrix.sum_apply,Matrix.add_apply,smul_apply,sub_apply,mul_apply,
    Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three,map_add,Derivation.leibniz] at h g base wt ⊢
  linear_combination h + g + base + Γ i a b * wt

/-- The two identities in (C6) now follow by contraction. The rate
is the vertical value of the connection in the Killing line. -/
theorem contract_connection (conn : CurveConnection F Γ)
    (kill : VerticalTriple F v 0) (lift : VerticalTriple F p 1)
    (trans : ∀ i, frameDerivative F i v = μ i • v) :
    ContractedMotion Γ (p ⬝ᵥ μ) p v := by
  constructor
  · funext k
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => congrArg (fun z => p i*z) (transport_vector conn trans i k))
    have base := lift.base (v k)
    simp only [connectionAlong,Matrix.sum_apply,Matrix.add_apply,smul_apply,mulVec,dotProduct,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three] at h base ⊢
    linear_combination h - base
  · ext a b
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => congrArg (fun z => p i*z) (transport_angular conn kill trans i a b))
    have base := lift.base (connectionAlong Γ v a b)
    have wt := lift.scale
    generalize connectionAlong Γ v = A at h base ⊢
    simp only [connectionAlong,Matrix.sum_apply,Matrix.add_apply,smul_apply,sub_apply,mul_apply,
      dotProduct,smul_eq_mul,Fin.sum_univ_three] at h base wt ⊢
    linear_combination h - base - A a b * wt

end Ericksen.AppendixJ
