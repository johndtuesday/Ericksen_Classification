import AppendixJ.SliceDifferentiation

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y R : Type*} [Field K] [Algebra ℂ K] [CommRing R] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {C : ConeDifferential Z B} {D : SliceCover K Y Z}

/-- The curve coordinate at y is the normalized polynomial reading
chosen by the closed tangent basis at y. -/
noncomputable def SliceFrames.parameter (F : SliceFrames C D) (i : Fin C.dim) (y : Y) : K :=
  (D.U y).generic (X ((F.U y).s i))

structure SliceCurve (F : SliceFrames C D) where
  i : Fin C.dim
  δ : Derivation ℂ K K
  normalized : δ (D.φ (X (F.T.s i))) = 1
  orders : CurveOrders K Y
  places : ScalePlaces orders F.atlas
  residues : ScalarResidues orders δ (F.parameter i)

noncomputable def SliceCurve.realize {F : SliceFrames C D}
    (c : SliceCurve F) (one : C.dim = 1) : ScaleCurveData F.atlas F.T.immersion where
  T := ⟨c.i,c.δ,slice_curve_column F c.δ one c.i c.normalized⟩
  orders := c.orders
  places := c.places
  f := F.parameter c.i
  coordinate y j := by
    have eq : j = c.i := Fin.ext (by have := j.isLt; have := c.i.isLt; omega)
    subst j
    exact slice_curve_coordinate F c.δ one c.i c.normalized y c.i
  change := slice_curve_change F c.δ one c.i c.normalized
  residues := c.residues
  readings := F.regular_brackets

/-- Only the top trace, intersection computation and scalar curve
inputs on the constructed frames remain after specifying the cover. -/
structure SliceInvariants (R : Type*) [CommRing R] (F : SliceFrames C D) where
  trace : ScaleTrace F.atlas
  intersection : (spatialRows F.T.A (verticalRow B D.φ.toRingHom D.p)).rank = 2 →
    IntersectionInput R F.atlas F.T.A (verticalRow B D.φ.toRingHom D.p)
  curve : (spatialRows F.T.A (verticalRow B D.φ.toRingHom D.p)).rank = 2 →
    C.dim = 1 → Nonempty (SliceCurve F)

noncomputable def SliceInvariants.geometry {F : SliceFrames C D} (H : SliceInvariants R F) :
    FamilyGeometry K Y R Z B where
  dim := C.dim
  S := F.atlas
  A := F.T.A
  h := verticalRow B D.φ.toRingHom D.p
  φ := D.φ
  chart := F.T.immersion
  fiber := F.fiber
  trace := H.trace
  intersection := H.intersection
  curve r one := (H.curve r one).map fun c => c.realize one

end Ericksen.AppendixJ
