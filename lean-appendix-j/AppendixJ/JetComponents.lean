import AppendixJ.JetSection
import AppendixJ.JetRescaling
import AppendixJ.JetTangent
import AppendixJ.ChartSpectrum
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Ericksen.AppendixJ.Jet
open MvPolynomial Algebra
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {s u : ℝ} {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem normalized_le (p : F.d 0 / F.d 1 = s) (q : F.d 2 / F.d 1 = u) :
    finiteIdeal (ascending s u) ≤ F.relations := by
  have e := finite_le (rescale F (inv_ne_zero F.simple.b))
  rw [rescale_ruler,p,q,rescale_relations] at e
  exact e

theorem quotient_dimension {I J : Ideal P} (le : J ≤ I) :
    trdeg ℂ (P ⧸ I) ≤ trdeg ℂ (P ⧸ J) := by
  let f : (P ⧸ J) →ₐ[ℂ] (P ⧸ I) :=
    ⟨Ideal.Quotient.factor le,fun _ => rfl⟩
  exact trdeg_le_of_surjective f (Ideal.Quotient.factor_surjective le)

/-- The finite ideal may be nonradical and may have additional components.
Only components through a tested point, and only those still capable of
violating the bound, need the local cylinder calculations. -/
def finiteTests : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u →
    ∀ I ∈ (finiteIdeal (ascending s u)).minimalPrimes, 3 < trdeg ℂ (P ⧸ I) →
      (∃ a : ℂ, a^2 ≠ 11 ∧ cylinderPoint a ∈ zeroLocus I) → ChartRows I s u

theorem finite_bound (tests : finiteTests) (hs : 0 < s) (hu : 0 < u)
    (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u) (I : Ideal P) [I.IsPrime]
    (containsRows : finiteIdeal (ascending s u) ≤ I) {a : ℂ}
    (good : a^2 ≠ 11) (hit : cylinderPoint a ∈ zeroLocus I) : trdeg ℂ (P ⧸ I) ≤ 3 := by
  obtain ⟨J,minJ,le⟩ := Ideal.exists_minimalPrimes_le containsRows
  have atJ := zeroLocus_anti_mono le hit
  haveI := minJ.1.1
  apply (quotient_dimension le).trans
  by_contra! large
  have input := tests s u hs hu s1 u1 su J minJ large ⟨a,good,atJ⟩
  exact (not_le_of_gt large) (input.bound hs hu s1 u1 su good atJ)

/-- Perform the chart change inside the generating frame. Then forget
the differential closure and work with a containing finite component. -/
theorem cylinder_bound [IsDomain A] (full : F.full) (pos : F.positive)
    (tests : finiteTests) {m : Fin 3} {a b : ℂ}
    (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) : trdeg ℂ A ≤ 3 := by
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq]
  exact finite_bound tests hs hu s1 u1 su _ (normalized_le G p q) good hit

end
end Ericksen.AppendixJ.Jet
