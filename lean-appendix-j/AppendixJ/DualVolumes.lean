import AppendixJ.ChartScalarTrace
import AppendixJ.OrdinaryQuotient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)

/-- The coefficient relative to the pulled-back affine volume, using
the orientation fixed by the logarithmic form. -/
noncomputable def affineCoefficient (p : J) (v : K) : K :=
  algebraMap π.E K (overlapProduct π.t p p)⁻¹ * (C.logVolume⁻¹ * v)

theorem affineCoefficient_mul (p : J) (b v : K) :
    affineCoefficient π C p (b*v) = b * affineCoefficient π C p v := by
  unfold affineCoefficient
  ring

theorem affineCoefficient_trace (p : J) (v : K) :
    Algebra.trace π.E K (affineCoefficient π C p v) =
      logarithmicPush π.E C v / overlapProduct π.t p p := by
  rw [affineCoefficient,← Algebra.smul_def,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem ordinary_iff_affine_trace (p : J) (v : K) :
    logarithmicPush π.E C v ∈ ordinaryVolumes π.t p ↔
      Algebra.trace π.E K (affineCoefficient π C p v) ∈ chartBase π.t p := by
  rw [affineCoefficient_trace,ordinary_iff_quotient π.independent.ne_zero]

theorem dual_iff_ordinary (p : J) (v : K) :
    affineCoefficient π C p v ∈ π.traceDual p ↔
      ∀ b ∈ (G.normalizedMap π.f p).range,
        logarithmicPush π.E C (b*v) ∈ ordinaryVolumes π.t p := by
  unfold FiniteBracketMap.traceDual
  simp only [Set.mem_setOf_eq,ordinary_iff_affine_trace,affineCoefficient_mul]

/-- No unramifiedness assumption enters the scalar case. -/
theorem regular_affine_coefficient (p : J) (v : K)
    (h : affineCoefficient π C p v ∈ (G.normalizedMap π.f p).range) :
    ∀ b ∈ (G.normalizedMap π.f p).range,
      logarithmicPush π.E C (b*v) ∈ ordinaryVolumes π.t p :=
  (dual_iff_ordinary π C p v).mp (π.ring_in_dual p h)

theorem push_pullback_volume (p : J) (nz : C.logVolume ≠ 0)
    {b : K} (hb : b ∈ (G.normalizedMap π.f p).range) :
    logarithmicPush π.E C (b * (algebraMap π.E K (overlapProduct π.t p p) * C.logVolume)) ∈
      ordinaryVolumes π.t p := by
  apply regular_affine_coefficient π C p _ _ b hb
  rw [affineCoefficient,mul_left_comm C.logVolume⁻¹,inv_mul_cancel₀ nz,mul_one,← map_mul,
    inv_mul_cancel₀ (overlapProduct_ne π.independent.ne_zero p p),map_one]
  exact one_mem _

variable (Δ : Fin m → Derivation ℂ K K)

/-- This is the residual condition at the different. It allows poles
in the affine coefficient if every integral pairing has regular trace. -/
def WedgeDuality (p : J) : Prop :=
  ∀ s : I → Fin 17, StrictMono s →
    affineCoefficient π C p (wedgeValue (coordinateRows (G.normalizedMap π.f p) Δ) s)
      ∈ π.traceDual p

theorem traceTests_iff_duality (p : J) :
    TraceTests π C Δ p ↔ WedgeDuality π C Δ p := by
  constructor
  · intro tests s hs
    rw [dual_iff_ordinary]
    exact fun _ hb => π.push_samples C p _ (fun b h => tests b h s hs) hb
  · intro h b hb s hs
    exact (dual_iff_ordinary π C p _).mp (h s hs) b (π.samples_mem p hb)

end Ericksen.AppendixJ
