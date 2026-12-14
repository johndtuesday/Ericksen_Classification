import AppendixJ.CurveTranslation

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [CharZero K] [Algebra ℂ K]
variable {D : CurveOrders K X} {C : CurveDegreeData D}
variable {p v d : Fin 3 → K} {Γ : Fin 3 → Matrix (Fin 3) (Fin 3) K}

/-- On a complete curve the center argument leaves only the translation
case in a given ruler. The translation must have null direction. -/
theorem surviving_motion_null (hd : ∀ i, d i ≠ 0) (sk : ∀ i, RulerSkew d (Γ i))
    (reg : RegularConnection D C.scaleFrame Γ) (lifts : LocalEulerLifts D C.scaleFrame p v)
    (mot : ContractedMotion Γ (algebraMap ℂ K C.rate) p v) (np : p ≠ 0) :
    d 0*v 0^2+d 1*v 1^2+d 2*v 2^2 = 0 := by
  have z : connectionAlong Γ v = 0 := by
    by_contra h
    exact rotating_curve_impossible hd sk reg lifts mot h np
  have nz := (mul_ne_zero_iff.mp (curve_center_rate C).proper).1
  apply skew_eigen_null hd (connection_skew sk p) nz
  simpa only [z,zero_mulVec,add_zero] using mot.translation

/-- Global exclusion from (C6), the regular local lifts, and curve
degree and residue data. All choices of t in the two rulers are local.
No nonvanishing locus for either angular matrix is supplied. -/
theorem no_contracted_curve (C : CurveDegreeData D) {s u : ℂ}
    (hs : s ≠ 0) (hu : u ≠ 0) (dif : u ≠ 1)
    (np : p ≠ 0) (nv : v ≠ 0) (prim : PrimitiveKernel D C.kernelFrame v)
    (lifts : LocalEulerLifts D C.scaleFrame p v)
    {Γ₁ Γ₂ : Fin 3 → Matrix (Fin 3) (Fin 3) K}
    (sk₁ : ∀ i, RulerSkew ![1,1,1] (Γ₁ i))
    (sk₂ : ∀ i, RulerSkew ![algebraMap ℂ K s,1,algebraMap ℂ K u] (Γ₂ i))
    (reg₁ : RegularConnection D C.scaleFrame Γ₁)
    (reg₂ : RegularConnection D C.scaleFrame Γ₂)
    (mot₁ : ContractedMotion Γ₁ (algebraMap ℂ K C.rate) p v)
    (mot₂ : ContractedMotion Γ₂ (algebraMap ℂ K C.rate) p v) : False := by
  have nonzero : ∀ i : Fin 3, ![algebraMap ℂ K s,1,algebraMap ℂ K u] i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hs,hu]
  have fst := surviving_motion_null (by intro i; fin_cases i <;> simp) sk₁ reg₁ lifts mot₁ np
  have snd := surviving_motion_null nonzero sk₂ reg₂ lifts mot₂ np
  exact fixed_kernel_impossible C prim nv (joint_square_ratios (s := s) (v := v) dif
    (by simpa using fst) (by simpa using snd))

end Ericksen.AppendixJ
