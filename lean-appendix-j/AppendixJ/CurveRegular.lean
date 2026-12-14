import AppendixJ.CurveDegree

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K]

/-- Contract one set of three connection matrices with a coefficient triple. -/
def connectionAlong (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K := ∑ i, v i • Γ i

theorem connection_shift (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K)
    (p v : Fin 3 → K) (t : K) :
    connectionAlong Γ (p+t • v) = connectionAlong Γ p + t • connectionAlong Γ v := by
  simp [connectionAlong,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

theorem connection_skew {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K} {d : Fin 3 → K}
    (skew : ∀ i, RulerSkew d (Γ i)) (v : Fin 3 → K) :
    RulerSkew d (connectionAlong Γ v) := by
  intro i j
  simp only [connectionAlong,Matrix.sum_apply,smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro n _
  linear_combination v n * skew n i j

theorem center_formula_scale (r : K) (G : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K)
    (t : K) : centerFormula r G (t • p) = t • centerFormula r G p := by
  simp only [centerFormula,mulVec_smul]
  module

theorem regular_contraction {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K} {q : Fin 3 → K}
    (O : Subring K) {s : K} (nz : s ≠ 0) (reg : ∀ i j k, s*Γ i j k ∈ O)
    (lift : ∀ i, s⁻¹*q i ∈ O) (j k) : connectionAlong Γ q j k ∈ O := by
  simp only [connectionAlong,Matrix.sum_apply,smul_apply,smul_eq_mul]
  apply O.sum_mem
  intro i _
  rw [show q i * Γ i j k = (s⁻¹*q i)*(s*Γ i j k) by field_simp; ring]
  exact O.mul_mem (lift i) (reg i j k)

theorem regular_action {G : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K}
    (O : Subring K) (reg : ∀ j k, G j k ∈ O) (hp : ∀ i, p i ∈ O) (i) :
    (G *ᵥ p) i ∈ O :=
  by
    simp only [mulVec,dotProduct]
    exact O.sum_mem (fun j _ => O.mul_mem (reg i j) (hp j))

variable [Algebra ℂ K] {D : CurveOrders K X}

theorem regular_center (x : X) (r : ℂ) {G : Matrix (Fin 3) (Fin 3) K} {p : Fin 3 → K}
    (reg : ∀ j k, G j k ∈ D.regular x) (hp : ∀ i, p i ∈ D.regular x) (i) :
    centerFormula (algebraMap ℂ K r) G p i ∈ D.regular x := by
  let O := D.regular x
  have a : ((algebraMap ℂ K r)*(algebraMap ℂ K r-2))⁻¹ ∈ O := by
    simpa only [map_inv₀,map_mul,map_sub,map_ofNat] using D.constant x ((r*(r-2))⁻¹)
  have b : 1-((algebraMap ℂ K r)-1)^2 ∈ O := by
    exact O.sub_mem O.one_mem (O.pow_mem (O.sub_mem (D.constant x r) O.one_mem) 2)
  have h := regular_action O reg hp
  exact O.mul_mem a (O.add_mem (O.add_mem (regular_action O reg h i) (h i)) (O.mul_mem b (hp i)))

/-- A lift can have poles in the chosen meromorphic trivialization.
A different lift may be used at each place, with no single global t. -/
def LocalEulerLifts (D : CurveOrders K X) (s : X → K) (p v : Fin 3 → K) : Prop :=
  ∀ x, ∃ t : K, ∀ i, (s x)⁻¹ * (p+t • v) i ∈ D.regular x

/-- The weight of the connection is one in every local scale frame. -/
def RegularConnection (D : CurveOrders K X) (s : X → K)
    (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ x i j k, s x*Γ i j k ∈ D.regular x

end Ericksen.AppendixJ
