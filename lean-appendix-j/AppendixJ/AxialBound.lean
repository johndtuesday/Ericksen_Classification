import AppendixJ.AxialProjection
import AppendixJ.AxialSeparation
import AppendixJ.PlusLayer

namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Jet
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

variable {s u : ℝ} {a : ℂ}

theorem uses_four : (mixedWeights.all fun z => decide (core z.2.1)) = true := by
  decide +kernel

theorem mixed_of_four (G : Graph s u a) (ha : a ≠ 0)
    (data : ∀ i, core i → Entry G i) :
    ∃ f ∈ Plus.quartics G, ∀ x t : ℂ,
      eval (collisionPlane a x t) f = mixedFactor.read a 0 * (x^2*t^2) := by
  apply mixed_equation
  intro z hz
  obtain ⟨⟨k,i,j⟩,mem,rfl⟩ := List.mem_map.mp hz
  have hi : core i := of_decide_eq_true (List.all_eq_true.mp uses_four _ mem)
  exact use_column ha true (realize G (data i hi)) (j := j)
    (List.all_eq_true.mp mixed_allowed _ mem)

/-- No denominator test or exceptional local layer occurs in this implication. -/
theorem binary_test (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1)
    (data : Comparison s u a) : Plus.BinaryTest s u a := by
  obtain ⟨G,e,rows⟩ := data
  have hr := fun i => realize G (rows i)
  exact separates G hu ua e (use_packet (parameter ua) mixed_allowed hr)
    (use_packet (parameter ua) axes_allowed hr)

theorem component_bound (spec : Angle.Simple s u) (hu : 0 < u)
    (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) (data : Comparison s u a)
    {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 := by
  obtain ⟨c,loss⟩ := Plus.at_collision spec eq ua
  exact Plus.binary_bound c loss (binary_test hu ua data) inc hit

/-- Only one positive real parameter, and both square roots, remain. -/
def Task : Prop :=
  ∀ u : ℝ, 0 < u → u ≠ 1 → ∀ a : ℂ, (u:ℂ)*a^2 = -1 → Comparison (u^2) u a

theorem positive_collision (h : Task) (hu : 0 < u) (ne : u ≠ 1)
    (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) : Plus.BinaryTest s u a := by
  subst s
  exact binary_test hu ua (h u hu ne a ua)

end
end Ericksen.AppendixJ.Axial
