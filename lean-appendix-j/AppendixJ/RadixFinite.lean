import AppendixJ.SweepTests
import AppendixJ.RadixGapCover
import AppendixJ.RadixRepresentatives

namespace Ericksen.AppendixJ.Radix
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

local notation "P" => MvPolynomial (Fin 17) ℂ

def points (d : Fin 3 → ℂ) := samples (Sweep.axisSet d)

theorem eighteen {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (lo : u < 1) :
    (points ![(s:ℂ),1,(u:ℂ)]).card = 18 := sample_size (Sweep.axis_size hs hu lo)

/-- One fixed list of eighteen points suffices simultaneously for
all the large components. No representative depends on the ideal I. -/
theorem reduce_hit {W I : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℝ} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))
    (q : I ∈ W.minimalPrimes) (large : 3 < Algebra.trdeg ℂ (P ⧸ I))
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0)
    (hit : cylinderState m a b ∈ zeroLocus I) :
    ∃ x ∈ points ![(s:ℂ),1,(u:ℂ)], x ∈ zeroLocus I := by
  have e : Third.mixing m a b ∈ Sweep.axisSet ![(s:ℂ),1,(u:ℂ)] m := by
    by_contra off
    exact (not_le_of_gt large) (Sweep.through_point H hs hu lo co q hit off)
  exact at_sample (S := Sweep.axisSet ![(s:ℂ),1,(u:ℂ)]) (H.component_stable q).split_weight nz hit e


open Jet Section

/-- The three specific denominator products are fixed. The endpoint
elimination is proved internally, leaving the seven relative sections
and the collision checks. -/
structure Remaining (s u : ℝ) : Prop where
  endpoint : Gap.Sections s u
  plus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = -Third.rankValue s u → Relative s u a plusSection
  minus : ∀ a : ℂ, a^2 ≠ 11 → s ≠ u^2 → a^2 = Third.rankValue s u → Relative s u a minusSection
  negative : ∀ a : ℂ, a^2 ≠ 11 → s = u^2 → a^2 = Third.rankValue s u →
    Relative s u a minusCollisionSection
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)

def Tasks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Remaining s u

theorem to_sweep (data : Tasks) : Sweep.Tests := by
  intro s u hs hu s1 u1 su
  have p := data s u hs hu s1 u1 su
  exact ⟨⟨_,Gap.endpoint p.endpoint⟩,p.plus,p.minus,p.negative,p.quartics,p.poles⟩

end
end Ericksen.AppendixJ.Radix
