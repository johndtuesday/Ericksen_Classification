import AppendixJ.ScaleCharts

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

noncomputable def differentialRow (Δ : I → Derivation ℂ K K) (x : K) : W :=
  fun i => Δ i x

noncomputable def scaleLog (Δ : I → Derivation ℂ K K) (x : K) : W :=
  fun i => Δ i x / x

theorem differentialRow_mul (Δ : I → Derivation ℂ K K) (a b : K) :
    differentialRow Δ (a*b) = a • differentialRow Δ b + b • differentialRow Δ a := by
  funext i
  exact (Δ i).leibniz a b

theorem scaleLog_mul (Δ : I → Derivation ℂ K K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    scaleLog Δ (a*b) = scaleLog Δ a + scaleLog Δ b := by
  funext i
  simp only [scaleLog,Derivation.leibniz,smul_eq_mul,Pi.add_apply]
  field_simp
  ring

/-- The atlas records genuine differentials. The coordinates of each
local cotangent basis can be chosen among regular functions. -/
structure DifferentialAtlas (S : ScaleAtlas K X m) (Δ : I → Derivation ℂ K K) : Prop where
  sectionLog : ∀ y, S.g y = scaleLog Δ (S.σ y)
  coordinate : ∀ y i, ∃ a ∈ S.O y, S.M y i = differentialRow Δ a
  regular : ∀ y a, a ∈ S.O y → FrameRegular S y (differentialRow Δ a)

variable (H : DifferentialAtlas S Δ)
include H

theorem DifferentialAtlas.log_unit (y : X) {a : K} (ha : a ∈ S.O y) (hu : a⁻¹ ∈ S.O y) :
    FrameRegular S y (scaleLog Δ a) := by
  have eq : scaleLog Δ a = a⁻¹ • differentialRow Δ a := by
    funext i
    exact div_eq_inv_mul _ _
  rw [eq]
  exact (H.regular y a ha).smul hu

theorem DifferentialAtlas.trivialization (y : X) {a : K} (na : a ≠ 0)
    (ha : S.σ y * a ∈ S.O y) (hu : (S.σ y * a)⁻¹ ∈ S.O y) :
    FrameRegular S y (S.g y - - scaleLog Δ a) := by
  rw [H.sectionLog,sub_neg_eq_add,← scaleLog_mul Δ (S.nz y) na]
  exact H.log_unit y ha hu

omit H in
/-- Chart j is the open on which the section with coefficient s j
trivializes the bundle. The section is measured in the generic frame. -/
def sectionOpen (S : ScaleAtlas K X m) (s : J → K) (j : J) : Set X :=
  {y | S.σ y * s j ∈ S.O y ∧ (S.σ y * s j)⁻¹ ∈ S.O y}

noncomputable def DifferentialAtlas.charts (H : DifferentialAtlas S Δ) (s : J → K)
    (ns : ∀ j, s j ≠ 0) : ScaleCharts S where
  U := sectionOpen S s
  γ j := -scaleLog Δ (s j)
  overlap := by
    intro j p y hj hp
    have e := (H.trivialization y (ns p) hp.1 hp.2).sub (H.trivialization y (ns j) hj.1 hj.2)
    rwa [sub_sub_sub_cancel_left] at e

theorem DifferentialAtlas.chart_log {s : J → K} (ns : ∀ j, s j ≠ 0)
    (i : I) (j : I) :
    ((H.charts s ns).γ 0 - (H.charts s ns).γ i.succ) j * (s i.succ / s 0) =
      Δ j (s i.succ / s 0) := by
  change (-(Δ j (s 0) / s 0) - -(Δ j (s i.succ) / s i.succ)) * _ = _
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
  have n := ns 0
  have u := ns i.succ
  field_simp
  ring

end Ericksen.AppendixJ
