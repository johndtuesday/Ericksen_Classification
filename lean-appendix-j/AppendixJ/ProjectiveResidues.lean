import AppendixJ.LogarithmicOrder
import AppendixJ.RegularDerivative

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (i : Fin A.dim) (δ : Derivation ℂ K K)

noncomputable def chartParameter (y : ProjectiveReading Z) : G.ring y.q y.x :=
  G.uniformizer y.slice ((F.U y).s i)

/-- Residues of forms written as their values on the chosen derivation.
Locally only regular differentials and a single simple pole are tested. -/
structure ProjectiveResidues (F : SliceFrames A (G.cover unit))
    (i : Fin A.dim) (δ : Derivation ℂ K K) where
  res : ProjectiveReading Z → K →ₗ[ℂ] ℂ
  regular : ∀ (y : ProjectiveReading Z) a, a ∈ G.ring y.q y.x → res y (δ (F.parameter i y) * a) = 0
  simple : ∀ y, logValue δ (res y) (chartParameter F i y : K) = 1
  finite : ∀ a, ∃ S : Finset (ProjectiveReading Z), ∀ y ∉ S, res y a = 0
  total : ∀ a, ∀ S : Finset (ProjectiveReading Z), (∀ y ∉ S, res y a = 0) →
    ∑ y ∈ S, res y a = 0

variable {F i δ} (R : ProjectiveResidues F i δ) (gen : PolynomialFractions G.φ) (one : A.dim = 1)
include gen one in
theorem ProjectiveResidues.tests (y : ProjectiveReading Z) :
    LogTests (chartParameter F i y) δ (R.res y) := by
  refine ⟨G.local_parameter y.slice A (F.U y) (F.V y) (F.same y) gen one i,R.simple y,?_⟩
  intro a ha
  obtain ⟨b,e⟩ := G.regular_differential y.slice A δ gen (F.U y) (F.reg y) one i a
  obtain ⟨c,hc⟩ := ha.exists_right_inv
  have inv : (a : K)⁻¹ = (c : K) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hc)
  unfold logValue
  rw [e,div_eq_mul_inv,inv,mul_assoc]
  exact R.regular y _ ((G.ring y.q y.x).mul_mem b.property c.property)

/-- Apply the residue sum to da/a. Integrality at each point
and the vanishing of the principal degree are both conclusions. -/
theorem log_principal {Y : Type} (O : Y → Subring K) (t : ∀ y, O y)
    (δ : Derivation ℂ K K) (r : Y → K →ₗ[ℂ] ℂ) (L : ∀ y, LogTests (t y) δ (r y))
    (finite : ∀ a, ∃ S : Finset Y, ∀ y ∉ S, r y a = 0)
    (total : ∀ a, ∀ S : Finset Y, (∀ y ∉ S, r y a = 0) → ∑ y ∈ S, r y a = 0)
    (a : K) : ∃ S : Finset Y, (∀ y ∉ S, (L y).index a = 0) ∧ ∑ y ∈ S, (L y).index a = 0 := by
  obtain ⟨S,h⟩ := finite (δ a / a)
  refine ⟨S,fun y hy => ?_,?_⟩
  · apply (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
    rw [Int.cast_zero,← (L y).cast_index]
    exact h y hy
  · apply (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
    rw [Int.cast_sum,Int.cast_zero]
    exact (Finset.sum_congr rfl fun y _ => ((L y).cast_index a).symm).trans (total _ S h)

noncomputable def ProjectiveResidues.orders (R : ProjectiveResidues F i δ)
    (gen : PolynomialFractions G.φ) (one : A.dim = 1) : CurveOrders K (ProjectiveReading Z) where
  regular y := G.ring y.q y.x
  constant y c := G.scalar_regular c y
  ord y := (R.tests gen one y).index
  product y := (R.tests gen one y).additive
  good y := (R.tests gen one y).nonnegative
  principal a _ := log_principal (Y := ProjectiveReading Z)
    (fun y : ProjectiveReading Z => G.ring y.q y.x) (fun y => chartParameter F i y) δ R.res
    (R.tests gen one) R.finite R.total a

theorem bracket_index (q : Fin 17) (h : cylinderWeight q = 1) : q.val < 9 := by
  fin_cases q <;> first | decide | exact absurd h (by decide)

theorem ProjectiveResidues.places : ScalePlaces (R.orders gen one) F.atlas := by
  refine ⟨fun y => rfl,?_,?_⟩
  · refine ⟨fun j => (G.φ (X (j.castLE (by decide))))⁻¹,
      fun y => ⟨y.q.val,bracket_index _ y.slice.weight⟩,fun y => rfl⟩
  · intro y z
    obtain ⟨b,hb⟩ := ((R.tests gen one y).unit_of_zero _ (F.atlas.nz y)
      (F.atlas.sectionReg y) z).exists_right_inv
    have e : (F.atlas.σ y)⁻¹ = (b : K) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hb)
    rw [e]
    exact b.property

end Ericksen.AppendixJ
