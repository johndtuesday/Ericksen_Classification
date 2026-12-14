import AppendixJ.LocalTraceDual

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

variable (Δ : Fin m → Derivation ℂ K K)

noncomputable def wedgeCoefficient (p : J) (s : I → Fin 17) : K :=
  affineCoefficient π C p (wedgeValue (coordinateRows (G.normalizedMap π.f p) Δ) s)

/-- Data obtained before checking regularity. The same list of primes
is used for every multiplier of each coordinate wedge. -/
structure PolePlan (p : J) where
  denominator : (I → Fin 17) → chartBase π.t p
  nonzero : ∀ s, denominator s ≠ 0
  clears : ∀ s, algebraMap π.E K (denominator s : π.E) * wedgeCoefficient π C Δ p s ∈
    (G.normalizedMap π.f p).range
  places : (I → Fin 17) → Finset (chartBase π.t p)
  factors : ∀ s, ∀ f ∈ places s, Prime f ∧ f ∣ denominator s
  criterion : ∀ s, ∀ b ∈ (G.normalizedMap π.f p).range,
    Algebra.trace π.E K (b * wedgeCoefficient π C Δ p s) ∈ chartBase π.t p ↔
      ∀ f ∈ places s, π.regularPair p (wedgeCoefficient π C Δ p s) b f

theorem pole_plan (gen : PolynomialFractions G.φ) (p : J) : Nonempty (PolePlan π C Δ p) := by
  choose d hd using fun s => π.target_denominator gen p (wedgeCoefficient π C Δ p s)
  choose bad ok using fun s => π.pair_places p _ (d s) (hd s).1 (hd s).2
  exact ⟨⟨d,fun s => (hd s).1,fun s => (hd s).2,bad,fun s => (ok s).1,fun s => (ok s).2⟩⟩

variable {π C Δ} {p : Fin (m+1)} (D : PolePlan π C Δ p)

def PolePlan.passes : Prop :=
  ∀ s : I → Fin 17, StrictMono s → ∀ b ∈ π.samples p,
    ∀ f ∈ D.places s, π.regularPair p (wedgeCoefficient π C Δ p s) b f

theorem PolePlan.iff_tests : D.passes ↔ TraceTests π C Δ p := by
  constructor
  · intro h b hb s hs
    rw [ordinary_iff_affine_trace,affineCoefficient_mul]
    exact (D.criterion s b (π.samples_mem p hb)).mpr (h s hs b hb)
  · intro tests s hs b hb
    apply (D.criterion s b (π.samples_mem p hb)).mp
    have h := tests b hb s hs
    rwa [ordinary_iff_affine_trace,affineCoefficient_mul] at h

theorem PolePlan.iff_duality : D.passes ↔ WedgeDuality π C Δ p :=
  D.iff_tests.trans (traceTests_iff_duality π C Δ p)

theorem PolePlan.no_poles (empty : ∀ s, StrictMono s → D.places s = ∅) : D.passes := by
  intro s hs b hb f hf
  simp [empty s hs] at hf

end Ericksen.AppendixJ
