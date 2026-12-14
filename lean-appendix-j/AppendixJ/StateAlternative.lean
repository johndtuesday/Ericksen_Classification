import AppendixJ.PolynomialFamily
import AppendixJ.RayConverse

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {s u : ℂ} (spec : SimpleRuler s 1 u) (sub : I ≤ Z)
  (M : ComponentFields I B)
  (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
  [Z.IsPrime] (L : PolynomialFamily Z B)

def CylinderReading (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) : Prop :=
  ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧
    ∀ j, F.col j = cylinderRates m a b j • jetEuler x

def HeisenbergReading (s u : ℂ) (x : Fin 17 → ℂ) : Prop :=
  ∃ (v w : ℂ) (k : ℂˣ), jointNullCenter s u ![1,v,w] ∧
    x = scale cylinderWeight k (heisenbergState v w)

include spec sub M co L

theorem PolynomialFamily.cylinder_at {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) (pos : 0 < (B.map (eval x)).rank) :
    CylinderReading x (B.map (eval x)) := by
  obtain ⟨one,lift⟩ := L.positive_stationary spec sub M co hx nx pos
  obtain ⟨χ,e⟩ := chart_evaluation I x (zeroLocus_anti_mono sub hx)
  let π := Ideal.Quotient.mkₐ ℂ I
  have mat : (fieldMatrix π M.D).map χ = B.map (eval x) := by
    unfold π
    rw [M.columns]
    ext a b
    exact e _
  have wt (j) : χ (M.E (π (X j))) = jetEuler x j := by
    unfold π
    rw [M.euler,e]
    simp [eulerRows,jetEuler]
  have lie (j k f) : χ (⁅M.D j,M.D k⁆ f) =
      ∑ t, constantCoeff x j k t * χ (M.D t f) := by
    have ev : eval x ∘ X = x := funext fun _ => eval_X _
    rw [M.br,map_sum]
    simp only [map_mul,e,bracket_row_eval,ev]
  have rows := co x hx nx
  rw [← mat] at rows one lift ⊢
  exact rank_one_cylinder π Ideal.Quotient.mk_surjective χ M.D M.E spec x nx wt M.hom lie rows one lift

/-- A dichotomy on the whole punctured family, before any tangent
test or assumption that the ambient dimension is too large. -/
theorem PolynomialFamily.alternatives :
    (∀ x ∈ zeroLocus Z, x ≠ 0 → B.map (eval x) = 0 ∧ HeisenbergReading s u x) ∨
    (∀ x ∈ zeroLocus Z, x ≠ 0 → (B.map (eval x)).rank = 1 ∧
      CylinderReading x (B.map (eval x))) := by
  by_cases h : ∃ x ∈ zeroLocus Z, x ≠ 0 ∧ (B.map (eval x)).rank = 0
  · obtain ⟨x,hx,nx,zero⟩ := h
    left
    intro y hy ny
    have eq := (L.fixed x hx nx y hy ny).1.trans zero
    exact ⟨spatial_zero_of_rank_zero _ eq,rank_zero_heisenberg spec ny (co y hy ny) eq⟩
  right
  intro x hx nx
  have pos := Nat.pos_of_ne_zero (fun e => h ⟨x,hx,nx,e⟩)
  exact ⟨(L.positive_stationary spec sub M co hx nx pos).1,L.cylinder_at spec sub M co hx nx pos⟩

end Ericksen.AppendixJ
