import AppendixJ.ClaspFinish

open Ericksen.AppendixJ MvPolynomial Jet Section
set_option maxHeartbeats 14000000
set_option maxRecDepth 45000

section
variable {s u : ℝ} {a : ℂ}

example (b : Collision.Place s u a) (H : Axial.PivotGraph s u a) :
    ArcJet.OpenValues H :=
  Contact.values b H

example (hu : 0 < u) (ne : u ≠ 1) (ua : (u:ℂ)*a^2 = -1) :
    Axial.Comparison (u^2) u a :=
  Contact.task u hu ne a ua

example (hu : 0 < u) (ne : u ≠ 1) (ua : (u:ℂ)*a^2 = -1) :
    Plus.BinaryTest (u^2) u a ∧ Plus.BinaryTest (u^2) u (-a) :=
  ⟨Contact.binary hu ne rfl ua,Contact.binary hu ne rfl (by rw [neg_sq,ua])⟩

example (hu : 0 < u) (ne : u ≠ 1) (ua : (u:ℂ)*a^2 = -1)
    {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending (u^2) u) ≤ I)
    (hit : cylinderPoint a ∈ zeroLocus I) : Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  Contact.local_bound (ArcJet.simple_square hu ne) hu rfl ua inc hit

example (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u) :
    Exact.Remaining s u :=
  Contact.sections s u hs hu s1 u1 su

example {W : Ideal (Poly 17)} {B : Matrix (Fin 17) (Fin 3) (Poly 17)}
    (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x))) :
    Algebra.trdeg ℂ (Poly 17 ⧸ W) ≤ 3 :=
  Contact.dimension H hs hu lo co

end

#print axioms Ericksen.AppendixJ.Contact.all_quadratics
#print axioms Ericksen.AppendixJ.Contact.all_cubics
#print axioms Ericksen.AppendixJ.Contact.values
#print axioms Ericksen.AppendixJ.Contact.comparison
#print axioms Ericksen.AppendixJ.Contact.task
#print axioms Ericksen.AppendixJ.Contact.binary
#print axioms Ericksen.AppendixJ.Contact.local_bound
#print axioms Ericksen.AppendixJ.Contact.sections
#print axioms Ericksen.AppendixJ.Contact.finite
#print axioms Ericksen.AppendixJ.Contact.chart_bound
#print axioms Ericksen.AppendixJ.Contact.frame_bound
#print axioms Ericksen.AppendixJ.Contact.dimension
