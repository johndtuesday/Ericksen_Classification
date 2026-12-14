import AppendixJ.ProjectiveCurve

set_option maxHeartbeats 1400000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K}

/-- Scalar data in a smooth curve chart. The derivative is with respect
to the centered coordinate. The map to the ground field evaluates functions. -/
structure ResidueCoordinate (O : Subring K) where
  t : O
  localRing : LocalParameter O t
  val : O →+* ℂ
  van : val t = 0
  unit : DetectsUnits val
  scalar : ∀ c : ℂ, algebraMap ℂ K c ∈ O
  fixes : ∀ c, val ⟨_,scalar c⟩ = c
  D : Derivation ℂ K K
  normalized : D (t : K) = 1
  preserves : ∀ a ∈ O, D a ∈ O

variable (U : ResidueCoordinate O)

theorem ResidueCoordinate.nz : (U.t : K) ≠ 0 :=
  fun e => U.localRing.nz (Subtype.ext e)

/-- Any field element has a finite pole bound. -/
theorem ResidueCoordinate.clear (a : K) : ∃ n : ℕ, (U.t : K)^n * a ∈ O := by
  obtain ⟨b,d,nd,h⟩ := U.localRing.fractions a
  obtain ⟨n,u,hu,e⟩ := U.localRing.factor d nd
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have z : (u : K) * v = 1 := congrArg Subtype.val hv
  rw [e,Subring.coe_mul,Subring.coe_pow] at h
  have eq : (U.t : K)^n * a = (b : K) * v := by
    rw [← h,← mul_assoc, mul_assoc (a * _),z,mul_one,mul_comm]
  exact ⟨n,eq.symm ▸ O.mul_mem b.property v.property⟩

theorem ResidueCoordinate.divide_zero (a : O) (h : U.val a = 0) :
    ∃ b : O, (a : K) = U.t * (b : K) := by
  obtain ⟨b,e⟩ := U.localRing.divides a (fun u => (u.map U.val).ne_zero h)
  exact ⟨b,congrArg Subtype.val e⟩

theorem ResidueCoordinate.split (a : O) :
    ∃ b : O, (a : K) = algebraMap ℂ K (U.val a) + U.t * (b : K) := by
  let c : O := ⟨_,U.scalar (U.val a)⟩
  obtain ⟨b,h⟩ := U.divide_zero (a-c) (by rw [map_sub,U.fixes,sub_self])
  exact ⟨b,(sub_eq_iff_eq_add'.mp h)⟩

/-- A term c/t can be regular only if its coefficient vanishes. -/
theorem ResidueCoordinate.no_simple_unit (c : ℂ)
    (h : algebraMap ℂ K c / (U.t : K) ∈ O) : c = 0 := by
  let a : O := ⟨_,h⟩
  have e : a * U.t = ⟨_,U.scalar c⟩ := Subtype.ext (div_mul_cancel₀ _ U.nz)
  rw [← U.fixes c,← e,map_mul,U.van,mul_zero]

/-- For a regular numerator w = t^n a, apply t times the derivative.
This identity also applies to a with a pole. -/
theorem ResidueCoordinate.euler_rule (a : K) (n : ℕ) :
    (U.t : K) * U.D ((U.t : K)^n * a) =
      (n : K) * ((U.t : K)^n * a) + (U.t : K)^n * ((U.t : K) * U.D a) := by
  have p : (U.t : K) * U.D ((U.t : K)^n) = (n : K) * (U.t : K)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,U.D.leibniz,U.normalized,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
      linear_combination (U.t : K) * ih
  rw [U.D.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination a * p

/-- If a derivative has at most a simple pole, its primitive is regular.
The leading pole of order n would contribute n times its unit coefficient. -/
theorem ResidueCoordinate.primitive_regular (a : K) (h : (U.t : K) * U.D a ∈ O) :
    a ∈ O := by
  obtain ⟨n,e⟩ := U.clear a
  induction n with
  | zero => simpa using e
  | succ n ih =>
    let w : O := ⟨_,e⟩
    let v : O := ⟨_,h⟩
    let b : O := ⟨_,U.preserves _ e⟩
    have eq : U.t * b = ((n+1 : ℕ) : O) * w + U.t^(n+1) * v := by
      apply Subtype.ext
      simp only [Subring.coe_mul,Subring.coe_add,Subring.coe_natCast,Subring.coe_pow]
      exact U.euler_rule a (n+1)
    have z := congrArg U.val eq
    rw [map_mul,map_add,map_mul,map_natCast,map_mul,map_pow,U.van,zero_pow (Nat.succ_ne_zero _),
      zero_mul,zero_mul,add_zero] at z
    obtain ⟨c,hc⟩ := U.divide_zero w
      ((mul_eq_zero.mp z.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n))
    apply ih
    have ec : (U.t : K)^n * a = (c : K) := by
      apply mul_left_cancel₀ U.nz
      rw [← mul_assoc,← pow_succ']
      exact hc
    exact ec.symm ▸ c.property

end Ericksen.AppendixJ
