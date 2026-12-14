import AppendixJ.ThirdProfiles
import AppendixJ.ThirdAngles
import AppendixJ.TransBound

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance] RingHom.ker_isPrime
variable {s u : ℝ} {a : ℂ}

/-- A cubic with the required slope on the ordinary independent cut. -/
theorem cubic (reg : Angle.regular s u (a^2)) (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    Pencil.Cubic s u a :=
  Polar.from_pairings reg alt (scalar_pair (Angle.regular_iff.mp reg).2.2.2.2.1)

theorem coefficients (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) : Coefficients s u a :=
  (Normal.higher_iff (chart_of_regular spec reg)).mp
    (Pencil.complete (chart_of_regular spec reg) (cubic reg alt))

theorem fixed_section (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (alt : (Angle.alt s u).eval (a^2) ≠ 0) :
    CubicData (shortSystem s u a) (Angle.input spec) a :=
  Pivot.fixed spec reg (coefficients spec reg alt)

variable {I : Ideal (Poly 17)} (spec : Angle.Simple s u) (inc : finiteIdeal (ascending s u) ≤ I)
include spec inc

theorem independent : IndependentData I :=
  Section.fixed_data inc spec fun _ _ reg alt => fixed_section spec reg alt

variable [I.IsPrime]

/-- The only input concerning the equations is inclusion of the finite
ideal. No certificate or tangent determinant occurs in this implication. -/
theorem separation (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I)) :
    ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I :=
  Pencil.separation spec inc large fun _ _ reg alt => cubic reg alt

theorem finite_contact (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I)) :
    {b : ℂ | cylinderPoint b ∈ zeroLocus I}.Finite := by
  obtain ⟨v,out⟩ := separation spec inc large
  apply finite_contact_of_ordinary_point cylinderPolynomials I
  refine ⟨v,?_⟩
  by_contra! h
  exact out h

omit [I.IsPrime] in
theorem point_bound (nz : a ≠ 0) (off : a^2 ∉ candidates s u)
    (hit : cylinderPoint a ∈ zeroLocus I) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))) ≤ 3 := by
  obtain ⟨reg,alt,iso⟩ := off_list spec nz off
  exact Section.point_dimension inc hit iso (fixed_section spec reg alt)

theorem component_bound (nz : a ≠ 0) (off : a^2 ∉ candidates s u)
    (hit : cylinderPoint a ∈ zeroLocus I) : Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 := by
  obtain ⟨reg,alt,iso⟩ := off_list spec nz off
  exact independent_component_bound I iso hit
    (Section.fixed_section inc hit (fixed_section spec reg alt))

theorem remaining_contact (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I)) (nz : a ≠ 0)
    (hit : cylinderPoint a ∈ zeroLocus I) : a^2 ∈ candidates s u := by
  by_contra h
  exact (not_le_of_gt large) (component_bound spec inc nz h hit)

/-- One list works for every component at the specified spectrum. -/
theorem uniform :
    ∃ S : Finset ℂ, S.card ≤ 20 ∧ ∀ a : ℂ, a ≠ 0 →
      cylinderPoint a ∈ zeroLocus I → 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I) → a^2 ∈ S :=
  ⟨candidates s u,count spec,fun _ nz hit large => remaining_contact spec inc large nz hit⟩

end
end Ericksen.AppendixJ.Third
