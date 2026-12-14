import AppendixJ.ClaspCollision
import AppendixJ.ClaspSections

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-- Endpoints and the positive collision, for every simple spectrum. -/
theorem sections : Exact.Tasks := all_sections task

/-- This also incorporates the two negative sections and the cases
of nonexceptional angle. -/
theorem finite : Jet.finiteTests := Exact.finite sections

theorem chart_bound (hs : 0 < s) (hu : 0 < u)
    (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    (I : Ideal (Poly 17)) [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (good : a^2 ≠ 11) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  Jet.finite_bound finite hs hu s1 u1 su I inc good hit

theorem frame_bound {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (F : LabelFrame A) (full : F.full) (pos : F.positive)
    {m : Fin 3} {b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    Algebra.trdeg ℂ A ≤ 3 :=
  Jet.cylinder_bound F full pos finite nz cyl

/-- The dimension theorem in the standalone invariant-ideal formulation.
The ideal need not be prime or radical. -/
theorem dimension {W : Ideal (Poly 17)} {B : Matrix (Fin 17) (Fin 3) (Poly 17)}
    (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x))) :
    Algebra.trdeg ℂ (Poly 17 ⧸ W) ≤ 3 :=
  dimension_from_tests finite H hs hu lo co

end
end Ericksen.AppendixJ.Contact
