import AppendixJ.ScaleFaces

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

variable {S : ScaleAtlas K X m}

/-- Regularity in the cotangent frame at z. -/
def FrameRegular (S : ScaleAtlas K X m) (z : X) (r : W) : Prop :=
  ∀ i, (r ᵥ* (S.M z)⁻¹) i ∈ S.O z

section
variable {z : X} {r s : Fin m → K}

theorem FrameRegular.zero : FrameRegular S z 0 := by
  intro i
  simp only [zero_vecMul,Pi.zero_apply]
  exact (S.O z).zero_mem

theorem FrameRegular.add (h : FrameRegular S z r) (k : FrameRegular S z s) :
    FrameRegular S z (r+s) := by
  intro i
  rw [add_vecMul,Pi.add_apply]
  exact (S.O z).add_mem (h i) (k i)

theorem FrameRegular.sub (h : FrameRegular S z r) (k : FrameRegular S z s) :
    FrameRegular S z (r-s) := by
  intro i
  rw [sub_vecMul,Pi.sub_apply]
  exact (S.O z).sub_mem (h i) (k i)

theorem FrameRegular.smul {a : K} (h : FrameRegular S z r) (ha : a ∈ S.O z) :
    FrameRegular S z (a • r) := by
  intro i
  rw [vecMul_smul,Pi.smul_apply]
  exact (S.O z).mul_mem ha (h i)

theorem frame_correction_regular {c : X → W} (hc : ∀ i, c z i ∈ S.O z) :
    FrameRegular S z (logCorrection S c z) := by
  intro i
  rw [logCorrection,vecMul_vecMul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (S.basis z)),
    vecMul_one]
  exact hc i

theorem regular_volume (A : Matrix I I K) (h : ∀ i, FrameRegular S z (A i)) :
    A.det * (S.M z)⁻¹.det ∈ S.O z := by
  let B : Matrix I I (S.O z) := Matrix.of (fun i j => ⟨(A * (S.M z)⁻¹) i j,h i j⟩)
  have e : (S.O z).subtype.mapMatrix B = A * (S.M z)⁻¹ := rfl
  rw [← det_mul,← e,← RingHom.map_det]
  exact B.det.property

end

/-- Logarithmic rows in the frames on the m+1 projection charts. -/
structure ScaleCharts (S : ScaleAtlas K X m) where
  U : J → Set X
  γ : J → W
  overlap : ∀ j p z, z ∈ U j → z ∈ U p → FrameRegular S z (γ j - γ p)

variable (C : ScaleCharts S)

def ScaleCharts.extendsAt (q : J) (u : K) : Prop :=
  ∀ z, (∀ j, j ≠ q → z ∈ C.U j) → u * (S.M z)⁻¹.det ∈ S.O z

/-- Sums of top forms regular across one of the omitted divisors. -/
def ScaleCharts.extensions [Algebra ℂ K] : Submodule ℂ K :=
  Submodule.span ℂ {u | ∃ q, C.extendsAt q u}

noncomputable def ScaleCharts.volume : K :=
  (mixedCup (fun _ => C.γ) id).det

end Ericksen.AppendixJ
