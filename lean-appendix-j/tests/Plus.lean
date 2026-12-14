import AppendixJ.PlusExact
import AppendixJ.PlusFixed
import AppendixJ.PlusLines

open Ericksen.AppendixJ MvPolynomial
namespace Stage35Checks
set_option maxHeartbeats 2400000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

example (spec : Angle.Simple s u) (h : a^2 = -Third.rankValue s u) :
    Plus.firstOrder s u a = Plus.graphIdeal s u a := by
  obtain ⟨v,w⟩ := Plus.positive_root spec h
  exact Plus.seven_exact v w

example (spec : Angle.Simple s u) (h : a^2 = -Third.rankValue s u) :
    (Angle.D s u).eval (a^2) = 0 ↔ (s:ℂ) = (u:ℂ)^2 := by
  obtain ⟨v,w⟩ := Plus.positive_root spec h
  exact Plus.head_iff v w

example (spec : Angle.Simple s u) (off : s ≠ u^2) (h : a^2 = -Third.rankValue s u) :
    Section.Relative s u a Plus.positive := Plus.at_positive spec h off

example (j : Fin 6) : Plus.positive.readings j =
    plusReadings (Plus.sequence j) ∧ Plus.positive.powers j = 2 := ⟨rfl,rfl⟩

example {I : Ideal P} [I.IsPrime] (spec : Angle.Simple s u)
    (inc : Jet.finiteIdeal (Jet.ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I)
    (h : a^2 = -Third.rankValue s u) (off : s ≠ u^2) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := Plus.prime_bound spec inc h off hit

example (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (off : u*s ≠ 1) :
    (Plus.samples ![(s:ℂ),1,(u:ℂ)]).card = 12 := by rw [Plus.exact_count hs hu lo,if_neg off]

example (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (on : u*s = 1) :
    (Plus.samples ![(s:ℂ),1,(u:ℂ)]).card = 14 := by rw [Plus.exact_count hs hu lo,if_pos on]

example (spec : Angle.Simple s u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1)
    (v : Fin 7 → ℂ) (h : ∀ q ∈ Plus.jets s u a, eval v q = 0) :
    v = collisionPlane a (v 0) (v 6) := by
  obtain ⟨c,hc⟩ := Plus.at_collision spec eq ua
  exact Plus.to_plane c hc v h

example (checks : Plus.Tasks) : Jet.finiteTests := Plus.finite checks

#print axioms Plus.seven_exact
#print axioms Plus.at_positive
#print axioms Plus.five_squares
#print axioms Plus.to_plane
#print axioms Plus.reduction_exists
#print axioms Plus.binary_bound
#print axioms Plus.prime_bound
#print axioms Plus.exact_count
#print axioms Plus.reduce_hit
#print axioms Plus.finite
#print axioms Plus.fixed_bound

end Stage35Checks
