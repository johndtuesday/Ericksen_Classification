import AppendixJ.IntersectionReduction

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)

variable [Z.IsPrime] (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z)
include Δ act gen cover
local notation "vrow" => verticalRow B G.φ.toRingHom G.p
local notation "srank" => Matrix.rank (spatialRows F.T.A vrow)

variable (dim : ∀ y : ProjectiveReading Z, ringKrullDim (P ⧸ RingHom.ker (G.localMap y.q)) = A.dim)
  (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
    ∃ c : ℂ, algebraMap ℂ K c = a)
include dim constant

/-- J.S2 on a selected prime family. The center tests and the
rank-two intersection hypotheses are separate. There is no trace,
residue, ramification, rank value, or incidence input. -/
theorem SliceFrames.cylinder_from_intersection {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal P) [I.IsPrime] (sub : I ≤ Z)
    (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (tests : CenterPivot I s u)
    (D : Fin 3 → Derivation ℂ (P ⧸ I) (P ⧸ I)) (E : Derivation ℂ (P ⧸ I) (P ⧸ I))
    (columns : fieldMatrix (Ideal.Quotient.mkₐ ℂ I) D = B.map (Ideal.Quotient.mkₐ ℂ I))
    (euler : ∀ i, E (Ideal.Quotient.mkₐ ℂ I (X i)) = Ideal.Quotient.mkₐ ℂ I (eulerRows i))
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, ⁅D i,D j⁆ f = ∑ n, Ideal.Quotient.mkₐ ℂ I (bracketRow X i j n) * D n f)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
    (fixed : FixedRanks Z B) (inter : 2 ≤ A.dim → srank = 2 →
      ∃ (S : Type) (_ring : CommRing S), IntersectionInput S F.atlas F.T.A vrow) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨S,r,⟨H⟩⟩ := F.geometry_of_intersection Δ act gen cover dim constant inter
  exact family_meets_cylinder spec I sub stable large tests D E columns euler hom br co fixed H

end Ericksen.AppendixJ
