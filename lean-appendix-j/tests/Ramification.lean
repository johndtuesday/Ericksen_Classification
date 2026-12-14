import AppendixJ.TraceIncidence

open Ericksen.AppendixJ Matrix

/-- The polar term cancels in the quadratic example on guide page 29. -/
example {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K]
    [Algebra E K] [FiniteDimensional E K] (degree : Module.finrank E K = 2)
    (σ : K ≃ₐ[E] K) (x : K) (nx : x ≠ 0) (flip : σ x = -x) (a b : E) :
    Algebra.trace E K ((algebraMap E K a + x * algebraMap E K b) / (2*x)) = b := by
  let z := algebraMap E K a / (2*x)
  have odd : σ z = -z := by unfold z; rw [map_div₀,σ.commutes,map_mul,map_ofNat,flip,mul_neg,div_neg_eq_neg_div]
  have van : Algebra.trace E K z = 0 := by
    have h := Algebra.trace_eq_of_algEquiv σ z
    rw [odd,map_neg] at h
    have dbl : (2 : E) * Algebra.trace E K z = 0 := by
      rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp dbl).resolve_left (by norm_num)
  have dec : (algebraMap E K a + x * algebraMap E K b) / (2*x) =
      z + algebraMap E K (b/2) := by
    unfold z
    rw [map_div₀,map_ofNat]
    field_simp; ring
  rw [dec,map_add,van,zero_add,Algebra.trace_algebraMap,degree,two_smul]
  ring

/-- The unit factors in the ramification equation need not be constant. -/
example {B V : Type} [CommRing B] [AddCommGroup V] [Module B V]
    (D : B →+ V) (leib : ∀ a b, D (a*b) = a • D b + b • D a)
    {t a b f : B} (eq : b*f = a*t^7) :
    t • (b • D f + f • D b) - t • (t^7 • D a) = ((7 : B)*(b*f)) • D t := by
  simpa using log_branch_rule D leib eq

/-- Swapping the pivot with the last coordinate preserves orientation. -/
example {K X : Type} [Field K] {S : ScaleAtlas K X 4} (C : ScaleCharts S) :
    (pivotMatrix C 4).det = C.logVolume := pivotMatrix_det C 4

/-- A repeated prime in the denominator is canceled one copy at a time. -/
example {T E : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
    [Field E] [Algebra T E] [IsFractionRing T E] (f a : T) (hf : Prime f) (x : E)
    (eq : algebraMap T E f ^ 2 * x = algebraMap T E a)
    (reg : ∀ b c : T, algebraMap T E b * (algebraMap T E f * x) = algebraMap T E c → f ∣ c) :
    f^2 ∣ a := by
  rw [pow_two,mul_assoc] at eq
  obtain ⟨d,rfl⟩ := reg f a eq
  rw [map_mul] at eq
  have h := mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr hf.ne_zero) eq
  rw [pow_two]
  exact mul_dvd_mul_left _ (reg 1 d (by rwa [map_one,one_mul]))

#print axioms branch_bound
#print axioms wedge_regularity
#print axioms wedgeCoefficient_dual
#print axioms TraceReduction.all_pass
#print axioms SliceFrames.scale_trace_all
#print axioms SliceFrames.state_rank
#print axioms SliceFrames.cylinder_from_intersection
