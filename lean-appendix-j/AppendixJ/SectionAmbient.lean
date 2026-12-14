import AppendixJ.AngleInput
import AppendixJ.JetComponents
import AppendixJ.SectionPole

namespace Ericksen.AppendixJ.Section
open MvPolynomial IsLocalRing Angle Jet
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] RingHom.ker_isPrime

def shortSystem (s u : ℝ) (a : ℂ) := fixedIdeal a (firstList (ascending s u))
def fullSystem (s u : ℝ) (a : ℂ) := fixedIdeal a (ambient (ascending s u))

variable {I : Ideal (Poly 17)} {s u : ℝ} {a : ℂ}
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I)
local notation "T" => Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))

include inc hit

theorem short_zero (i : Fin 214) :
    aeval (sectionCoordinates I a hit) (firstList (ascending s u) i) = 0 := by
  have h := localized inc hit (Fin.castAdd 486 i)
  rwa [ambient,Fin.append_left] at h

theorem fixed_section {U : FixedAngleInput} (data : CubicData (shortSystem s u a) U a) :
    IndependentCut U a (displacement a (sectionCoordinates I a hit)) :=
  cubic_cut _ (section_point_generators I a hit) (short_zero inc hit) data

theorem collision_section (data : QuarticData (fullSystem s u a) a) :
    FixedCollisionData a (displacement a (sectionCoordinates I a hit)) :=
  quartic_cut _ (section_point_generators I a hit) (localized inc hit) data

theorem pole_section (data : PoleData (fullSystem s u a)) : LiftedLayer T := by
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a hit)).primeCompl _ inferInstance
  exact pole_layer _ (section_point_generators I a hit) (localized inc hit) data

theorem point_dimension {U : FixedAngleInput} (iso : TiltIsolation U a)
    (data : CubicData (shortSystem s u a) U a) : ringKrullDim T ≤ 3 := by
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a hit)).primeCompl _ inferInstance
  exact independent_local_bound iso _ (section_point_generators I a hit)
    (fixed_section inc hit data)

omit hit in
theorem fixed_data (h : Simple s u)
    (data : ∀ a : ℂ, a ≠ 0 → regular s u (a^2) → (alt s u).eval (a^2) ≠ 0 →
      CubicData (shortSystem s u a) (input h) a) : IndependentData I := by
  refine ⟨input h,?_⟩
  intro b bn piv _ mem
  obtain ⟨cn,an⟩ := independent_iff.mp piv
  exact fixed_section inc mem (data b bn ⟨pow_ne_zero _ bn,cn⟩ an)

omit hit in
/-- One ordinary specialization suffices for separation. No claim is
needed about the remaining angles of the same line. -/
theorem separate [I.IsPrime] (h : Simple s u) (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I))
    (data : ∃ a : ℂ, TiltIsolation (input h) a ∧ CubicData (shortSystem s u a) (input h) a) :
    ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I := by
  obtain ⟨b,iso,rows⟩ := data
  exact ⟨b,fun mem => (not_le_of_gt large)
    (independent_component_bound I iso mem (fixed_section inc mem rows))⟩

end
end Ericksen.AppendixJ.Section
