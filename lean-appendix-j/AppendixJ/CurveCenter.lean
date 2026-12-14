import AppendixJ.CurveRegular

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {C : CurveDegreeData D} {p v d : Fin 3 → K} {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K}

/-- The two contracted identities in (C6), over the field of rational
functions in a meromorphic frame. -/
structure ContractedMotion (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K) (r : K)
    (p v : Fin 3 → K) : Prop where
  translation : connectionAlong Γ p *ᵥ v = r • v + connectionAlong Γ v *ᵥ p
  rotation : connectionAlong Γ p * connectionAlong Γ v -
    connectionAlong Γ v * connectionAlong Γ p = (r-1) • connectionAlong Γ v

variable [CharZero K]

/-- After division by the scale frame each center coordinate belongs
to the local ring. Rotation is required in the function field only. -/
theorem center_extends (hd : ∀ i, d i ≠ 0) (sk : ∀ i, RulerSkew d (Γ i))
    (reg : RegularConnection D C.scaleFrame Γ) (lifts : LocalEulerLifts D C.scaleFrame p v)
    (mot : ContractedMotion Γ (algebraMap ℂ K C.rate) p v)
    (rot : connectionAlong Γ v ≠ 0) (x : X) (i : Fin 3) :
    centerFormula (algebraMap ℂ K C.rate) (connectionAlong Γ p) p i / C.scaleFrame x ∈
      D.regular x := by
  obtain ⟨t,h⟩ := lifts x
  have g := regular_contraction (D.regular x) (C.scale.nz x) (reg x) h
  have hp : ∀ j, ((C.scaleFrame x)⁻¹ • (p+t • v)) j ∈ D.regular x := h
  have r := regular_center (D := D) x C.rate g hp i
  rw [center_formula_scale,connection_shift,
    center_formula_shift hd (connection_skew sk p) (connection_skew sk v)
      rot (curve_center_rate C) mot.rotation mot.translation] at r
  rw [div_eq_inv_mul]
  exact r

/-- The contradiction on a complete curve in the rotating case.
A zero of the angular matrix at a special point causes no denominator. -/
theorem rotating_curve_impossible (hd : ∀ i, d i ≠ 0) (sk : ∀ i, RulerSkew d (Γ i))
    (reg : RegularConnection D C.scaleFrame Γ) (lifts : LocalEulerLifts D C.scaleFrame p v)
    (mot : ContractedMotion Γ (algebraMap ℂ K C.rate) p v)
    (rot : connectionAlong Γ v ≠ 0) (np : p ≠ 0) : False := by
  have z : centerFormula (algebraMap ℂ K C.rate) (connectionAlong Γ p) p = 0 := by
    funext i
    exact negative_section C.scale C.positive _ (fun x => center_extends hd sk reg lifts mot rot x i)
  have h := (moving_shared_center hd (connection_skew sk p) (connection_skew sk v)
    rot (curve_center_rate C) mot.rotation mot.translation).1
  rw [z,mulVec_zero] at h
  exact np h.symm

end Ericksen.AppendixJ
