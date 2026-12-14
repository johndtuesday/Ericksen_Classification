import AppendixJ.CollisionDimension
import AppendixJ.ZeroLayer

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

/-- All five factors from the specialization table in J.6.5. -/
def collisionDenominator (a : ℂ) : ℂ :=
  (84*a^4-1325*a^2+84) * (9*a^4+26*a^2+9) * (a^2+2*a-1) * (a^2-2*a-1) * (a^4+6*a^2+1)

/-- Clearing u² in an even quartic is reversible on the collision locus. -/
theorem collision_quartic_zero {u : ℝ} {a : ℂ} (ua : (u : ℂ)*a^2 = -1)
    (m n k : ℝ) :
    (m : ℂ)*a^4 + (n : ℂ)*a^2 + (k : ℂ) = 0 ↔ m - n*u + k*u^2 = 0 := by
  have nonzero : (u : ℂ) ≠ 0 := by intro h; simp [h] at ua
  have eq : (u : ℂ)^2*((m : ℂ)*a^4 + (n : ℂ)*a^2 + (k : ℂ)) =
      ((m - n*u + k*u^2 : ℝ) : ℂ) := by
    push_cast
    linear_combination ((m : ℂ)*((u : ℂ)*a^2-1)+(n : ℂ)*u) * ua
  rw [← Complex.ofReal_eq_zero, ← eq, mul_eq_zero, or_iff_right (pow_ne_zero _ nonzero)]

/-- On positive real spectra only two of the five listed factors can
vanish. The product of the two nonsymmetric factors is an even quartic. -/
theorem collision_pole_iff {u : ℝ} (hu : 0 < u) {a : ℂ} (ua : (u : ℂ)*a^2 = -1) :
    collisionDenominator a = 0 ↔ 9-26*u+9*u^2 = 0 ∨ 1-6*u+u^2 = 0 := by
  have h1 : 84*a^4-1325*a^2+84 ≠ 0 :=
    (div_ne_zero_iff.mp (collision_coefficient_ne_zero hu ua)).2
  have prod : (a^2+2*a-1)*(a^2-2*a-1) = a^4-6*a^2+1 := by ring
  have h2 : a^4-6*a^2+1 ≠ 0 := by
    have nz : (1:ℝ) - (-6)*u + 1*u^2 ≠ 0 := by nlinarith
    have hh := mt (collision_quartic_zero ua 1 (-6) 1).mp nz
    simpa [sub_eq_add_neg] using hh
  have h3 : 9*a^4+26*a^2+9 = 0 ↔ 9-26*u+9*u^2 = 0 := by
    simpa using collision_quartic_zero ua 9 26 9
  have h4 : a^4+6*a^2+1 = 0 ↔ 1-6*u+u^2 = 0 := by
    simpa using collision_quartic_zero ua 1 6 1
  unfold collisionDenominator
  rw [mul_assoc _ (a^2+2*a-1), prod, mul_eq_zero, mul_eq_zero,
    or_iff_left h2, mul_eq_zero, or_iff_right h1, h3, h4]

/-- A characteristic-zero layer on some three-cut section. A finite-field
receipt alone is not a term of this type. No value of the layer is fixed. -/
def LiftedLayer (A : Type*) [CommRing A] [IsLocalRing A] : Prop :=
  ∃ x y z : A, ∃ e : ℕ, Ideal.span {x,y,z} ≤ maximalIdeal A ∧
    maximalIdeal A ^ e ≤ Ideal.span {x,y,z} ⊔ maximalIdeal A ^ (e+1)

theorem lifted_layer_dimension {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (lifted : LiftedLayer A) : ringKrullDim A ≤ 3 := by
  obtain ⟨x,y,z,e,through,layer⟩ := lifted
  exact affine_three_cut_dimension x y z (isolated_of_zero_layer _ through e layer)

attribute [local instance] RingHom.ker_isPrime
local notation "R" => MvPolynomial (Fin 17) ℂ

/-- Use the quartics on their domain and a lifted layer at either of the
two possible positive-spectrum poles. The lifts remain explicit inputs. -/
theorem collision_bound_on_cover (I : Ideal R) [I.IsPrime] {u : ℝ} (hu : 0 < u)
    (a : ℂ) (ua : (u : ℂ)*a^2 = -1) (hit : cylinderPoint a ∈ zeroLocus I)
    (regular : collisionDenominator a ≠ 0 → FixedCollisionData a
      (fun i => sectionCoordinates I a hit i - algebraMap ℂ _ (cylinderPoint a i)))
    (poles : 9-26*u+9*u^2 = 0 ∨ 1-6*u+u^2 = 0 →
      LiftedLayer (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit)))) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  by_cases bad : collisionDenominator a = 0
  · let G := Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))
    haveI : IsNoetherianRing G := IsLocalization.isNoetherianRing
      (RingHom.ker (sectionEvaluation I a hit)).primeCompl _ inferInstance
    have small := lifted_layer_dimension (poles ((collision_pole_iff hu ua).mp bad))
    simpa using affine_trdeg_of_closed_point (sectionEvaluation I a hit) 3 (by simpa using small)
  · exact collision_component_bound I hu a ua hit (regular bad)

end Ericksen.AppendixJ
