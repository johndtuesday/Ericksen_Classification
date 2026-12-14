import AppendixJ.ScaleDifferentials
import AppendixJ.ChartDenominators

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

variable {S : ScaleAtlas K X m} {C : ScaleCharts S}
variable [Algebra ℂ K] {Δ : Fin m → Derivation ℂ K K}

/-- Scalar localization data on each open. Equality n = d a in
the function field avoids a choice of a presentation of a fraction. -/
structure ScalarCharts (S : ScaleAtlas K X m) (U : J → Set X) where
  A : J → Subring K
  regular : ∀ j z, z ∈ U j → A j ≤ S.O z
  points : ∀ j (M : Ideal (A j)), M.IsMaximal →
    ∃ y ∈ U j, ∀ a ∈ M, (a : K) ≠ 0 → (a : K)⁻¹ ∉ S.O y
  fraction : ∀ j y, y ∈ U j → ∀ a ∈ S.O y,
    ∃ d : A j, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ S.O y ∧ (d : K) * a ∈ A j

variable {U : Fin (m+1) → Set X} (L : ScalarCharts S U)

def ScalarCharts.clearable (j : J) (y : X) (r : W) : Prop :=
  ∃ d : L.A j, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ S.O y ∧
    ∀ z ∈ U j, FrameRegular S z ((d : K) • r)

section
omit [Algebra ℂ K]
variable {j : Fin (m+1)} {y : X} {r s : Fin m → K}

theorem ScalarCharts.add (hr : L.clearable j y r) (hs : L.clearable j y s) :
    L.clearable j y (r+s) := by
  obtain ⟨d,nd,ud,hd⟩ := hr
  obtain ⟨e,ne,ue,he⟩ := hs
  refine ⟨d * e,mul_ne_zero nd ne,?_,fun z hz => ?_⟩
  · change ((d : K) * (e : K))⁻¹ ∈ S.O y
    rw [mul_inv]
    exact (S.O y).mul_mem ud ue
  change FrameRegular S z (((d : K) * (e : K)) • (r+s))
  rw [smul_add]
  apply FrameRegular.add
  · rw [mul_comm,MulAction.mul_smul]
    exact (hd z hz).smul (L.regular j z hz e.property)
  · rw [MulAction.mul_smul]
    exact (he z hz).smul (L.regular j z hz d.property)

theorem ScalarCharts.smul (hy : y ∈ U j) {a : K} (ha : a ∈ S.O y)
    (hr : L.clearable j y r) : L.clearable j y (a • r) := by
  obtain ⟨d,nd,ud,hd⟩ := L.fraction j y hy a ha
  obtain ⟨e,ne,ue,he⟩ := hr
  refine ⟨d * e,mul_ne_zero nd ne,?_,fun z hz => ?_⟩
  · change ((d : K) * (e : K))⁻¹ ∈ S.O y
    rw [mul_inv]
    exact (S.O y).mul_mem ud ue
  change FrameRegular S z (((d : K) * (e : K)) • a • r)
  rw [← MulAction.mul_smul,mul_right_comm,MulAction.mul_smul]
  exact (he z hz).smul (L.regular j z hz hd)

theorem ScalarCharts.sum (f : I → W) (h : ∀ i, L.clearable j y (f i)) (t : Finset I) :
    L.clearable j y (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨1,one_ne_zero,?_,fun z _ => ?_⟩
    · change (1 : K)⁻¹ ∈ S.O y
      rw [inv_one]
      exact (S.O y).one_mem
    · rw [smul_zero]
      exact FrameRegular.zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact L.add (h i) ih

end

/-- If d clears a, then d² clears da, by the product rule. -/
theorem ScalarCharts.differential (H : DifferentialAtlas S Δ) (j : J) (y : X)
    (hy : y ∈ U j) (a : K) (ha : a ∈ S.O y) :
    L.clearable j y (differentialRow Δ a) := by
  obtain ⟨d,nd,ud,hd⟩ := L.fraction j y hy a ha
  refine ⟨d * d,mul_ne_zero nd nd,?_,fun z hz => ?_⟩
  · change ((d : K) * (d : K))⁻¹ ∈ S.O y
    rw [mul_inv]
    exact (S.O y).mul_mem ud ud
  have r := L.regular j z hz d.property
  have t := L.regular j z hz hd
  have e := ((H.regular z _ t).smul r).sub ((H.regular z _ r).smul t)
  rw [differentialRow_mul,smul_add,← MulAction.mul_smul,← MulAction.mul_smul,
    add_sub_cancel_right] at e
  exact e

theorem ScalarCharts.row (H : DifferentialAtlas S Δ) (j : J) (y : X)
    (hy : y ∈ U j) (r : W) (hr : FrameRegular S y r) : L.clearable j y r := by
  let b := r ᵥ* (S.M y)⁻¹
  have e : (∑ i, b i • S.M y i) = r := by
    have eq : (∑ i, b i • S.M y i) = b ᵥ* S.M y := by
      funext k
      rw [Finset.sum_apply]
      rfl
    rw [eq,show b = r ᵥ* (S.M y)⁻¹ from rfl,vecMul_vecMul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (S.basis y)),vecMul_one]
  rw [← e]
  apply L.sum
  intro i
  apply L.smul hy (hr i)
  obtain ⟨a,ha,ea⟩ := H.coordinate y i
  rw [ea]
  exact L.differential H j y hy a ha

def DifferentialAtlas.locality (H : DifferentialAtlas S Δ) {s : J → K}
    (ns : ∀ j, s j ≠ 0) (data : ScalarCharts S (sectionOpen S s)) :
    ChartLocality (H.charts s ns) where
  A := data.A
  regular := data.regular
  points := data.points
  germ j y hy := H.trivialization y (ns j) hy.1 hy.2
  fraction := data.row H

end Ericksen.AppendixJ
