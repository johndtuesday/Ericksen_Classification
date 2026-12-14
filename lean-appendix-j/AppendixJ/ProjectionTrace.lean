import AppendixJ.ChartSampling
import AppendixJ.ChartOrientation
import AppendixJ.LaurentCharts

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

variable [Algebra ℂ K] {E : Type} [Field E] [Algebra ℂ E] [Algebra E K] [IsScalarTower ℂ E K]
  [FiniteDimensional E K] {t : Fin m → E}

/-- Push a top form down in the logarithmic basis. Regularity at a
ramification point requires a separate geometric argument. -/
noncomputable def logarithmicPush (E : Type) [Field E] [Algebra ℂ E] [Algebra E K]
    [IsScalarTower ℂ E K] (C : ScaleCharts S) : K →ₗ[ℂ] E :=
  ((Algebra.trace E K).restrictScalars ℂ).comp (LinearMap.mulLeft ℂ C.logVolume⁻¹)

/-- On the pullback of logarithmic volume the trace gives the degree. -/
theorem logarithmicPush_volume (E : Type) [Field E] [Algebra ℂ E] [Algebra E K]
    [IsScalarTower ℂ E K] [FiniteDimensional E K] (h : C.logVolume ≠ 0) :
    logarithmicPush E C C.logVolume = (Module.finrank E K : E) := by
  change Algebra.trace E K (C.logVolume⁻¹ * C.logVolume) = _
  rw [inv_mul_cancel₀ h,← map_one (algebraMap E K),Algebra.trace_algebraMap,nsmul_eq_mul,mul_one]

/-- Relative to logarithmic volume, the trace of an extending form
must be a sum of ordinary affine top forms on the indicated open. -/
def RegularPush (C : ScaleCharts S) (t : I → E) : Prop :=
  ∀ q u, C.extendsAt q u → logarithmicPush E C u ∈ affineVolumes t q

omit [FiniteDimensional E K] in
theorem push_extensions (ht : AlgebraicIndependent ℂ t) (reg : RegularPush (E := E) C t) :
    C.extensions ≤ (awayFromConstant t).comap (logarithmicPush E C) := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨q,h⟩
  exact affineVolumes_le ht q (reg q u h)

theorem logVolume_survives (ht : AlgebraicIndependent ℂ t) (nz : C.logVolume ≠ 0)
    (reg : RegularPush (E := E) C t) : C.logVolume ∉ C.extensions := by
  intro mem
  have h : logarithmicPush E C C.logVolume ∈ awayFromConstant t := push_extensions ht reg mem
  rw [logarithmicPush_volume E nz] at h
  have pos : 0 < Module.finrank E K := Module.finrank_pos
  have ne : (Module.finrank E K : E) ≠ 0 := by
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
    exact_mod_cast pos.ne'
  have e := (awayFromConstant t).smul_mem (Module.finrank E K : ℂ)⁻¹ h
  rw [Algebra.smul_def,map_inv₀,map_natCast,inv_mul_cancel₀ ne] at e
  exact laurent_constant_separated ht e

theorem chartVolume_survives (ht : AlgebraicIndependent ℂ t) (nz : C.logVolume ≠ 0)
    (reg : RegularPush (E := E) C t) : C.volume ∉ C.extensions := by
  intro h
  rw [C.orientation] at h
  have e := C.extensions.smul_mem (((-1 : ℂ) ^ m)⁻¹) h
  rw [Algebra.smul_def,map_inv₀,map_pow,map_neg,map_one,inv_mul_cancel_left₀
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))] at e
  exact logVolume_survives ht nz reg e

/-- Higher-dimensional trace from a finite extension with a regular
pushforward in the chosen coordinate charts. -/
theorem scale_trace_of_projection (L : ChartLocality C) (ht : AlgebraicIndependent ℂ t)
    (nz : C.logVolume ≠ 0) (reg : RegularPush (E := E) C t) : Nonempty (ScaleTrace S) :=
  scale_trace_of_charts L (chartVolume_survives ht nz reg)

theorem scale_top_of_projection (L : ChartLocality C) (ht : AlgebraicIndependent ℂ t)
    (nz : C.logVolume ≠ 0) (reg : RegularPush (E := E) C t) : ScaleTop S :=
  scale_top_of_charts L (chartVolume_survives ht nz reg)

end Ericksen.AppendixJ
