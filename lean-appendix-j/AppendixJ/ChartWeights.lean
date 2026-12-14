import AppendixJ.ScaleCharts
import AppendixJ.VertexOmission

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

/-- One finite partition on each chart. Raising d to the mth power
allows all m rows to use the same reading. -/
structure ChartWeights (C : ScaleCharts S) where
  P : VertexWeights J X K
  c : J → X → K
  d : J → X → K
  weight : ∀ j y, P.w j y = c j y * d j y ^ m
  regular : ∀ j y z, z ∈ C.U j → c j y ∈ S.O z ∧ d j y ∈ S.O z
  move : ∀ j y z, z ∈ C.U j → FrameRegular S z (d j y • (S.g y - C.γ j))

variable (D : ChartWeights C)

def ChartWeights.admissible (a : J → X → W) : Prop :=
  ∀ j y z, z ∈ C.U j → FrameRegular S z (D.d j y • (a j y - C.γ j))

theorem ChartWeights.reference : D.admissible (fun j _ => C.γ j) := by
  intro j y z _
  simp only [sub_self,smul_zero]
  exact FrameRegular.zero

theorem ChartWeights.reading : D.admissible (fun _ => S.g) := D.move

def ChartWeights.clears (b : X → W) : Prop :=
  ∀ j y z, z ∈ C.U j → FrameRegular S z (D.d j y • logCorrection S b y)

theorem ChartWeights.corrected {b : X → W} (h : D.clears b) :
    D.admissible (fun _ => scaleForm S b) := by
  intro j y z hz
  change FrameRegular S z (D.d j y • (S.g y + logCorrection S b y - C.γ j))
  rw [add_sub_right_comm,smul_add]
  exact (D.move j y z hz).add (h j y z hz)

theorem ChartWeights.product_regular (t : Finset J) (x : V) (z : X)
    (hz : ∀ j ∈ t, z ∈ C.U j) : ∏ j ∈ t, D.d j (x j) ∈ S.O z :=
  (S.O z).prod_mem fun j hj => (D.regular j _ z (hz j hj)).2

theorem ChartWeights.clear_product {a : J → X → W} (ha : D.admissible a)
    (t : Finset J) (x : V) (z : X) (hz : ∀ j ∈ t, z ∈ C.U j) {j : J} (hj : j ∈ t) :
    FrameRegular S z ((∏ l ∈ t, D.d l (x l)) • (a j (x j) - C.γ j)) := by
  rw [← Finset.prod_erase_mul t (fun l => D.d l (x l)) hj,MulAction.mul_smul]
  exact (ha j (x j) z (hz j hj)).smul
    (D.product_regular _ x z (fun l h => hz l (Finset.mem_of_mem_erase h)))

theorem ChartWeights.clear_difference {a b : J → X → W} (ha : D.admissible a)
    (hb : D.admissible b) (t : Finset J) (x : V) (z : X)
    (hz : ∀ j ∈ t, z ∈ C.U j) {j p : J} (hj : j ∈ t) (hp : p ∈ t) :
    FrameRegular S z ((∏ l ∈ t, D.d l (x l)) • (a j (x j) - b p (x p))) := by
  have e : a j (x j) - b p (x p) =
      ((a j (x j) - C.γ j) - (b p (x p) - C.γ p)) + (C.γ j - C.γ p) := by abel
  rw [e,smul_add,smul_sub]
  exact ((D.clear_product ha t x z hz hj).sub (D.clear_product hb t x z hz hp)).add
    ((C.overlap j p z (hz j hj) (hz p hp)).smul (D.product_regular t x z hz))

/-- Clear denominators before taking the determinant in the local frame. -/
theorem ChartWeights.weighted_det (A : Matrix I I K) (t : Finset J) (x : V)
    (z : X) (hz : ∀ j ∈ t, z ∈ C.U j)
    (h : ∀ i, FrameRegular S z ((∏ j ∈ t, D.d j (x j)) • A i)) :
    (∏ j ∈ t, D.P.w j (x j)) * A.det * (S.M z)⁻¹.det ∈ S.O z := by
  have reg := regular_volume ((∏ j ∈ t, D.d j (x j)) • A) (S := S) (z := z) h
  rw [det_smul,Fintype.card_fin] at reg
  simp only [D.weight,Finset.prod_mul_distrib,← Finset.prod_pow,mul_assoc] at *
  exact (S.O z).mul_mem ((S.O z).prod_mem fun j hj => (D.regular j _ z (hz j hj)).1) reg

end Ericksen.AppendixJ
