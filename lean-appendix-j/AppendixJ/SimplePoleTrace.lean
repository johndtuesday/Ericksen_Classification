import AppendixJ.LocalCompression

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open LinearMap Module
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)
local notation "B" => (U.space : Type)

/-- The commutator of the inverse shift and the shift has rank one.
It projects onto a vector with constant coefficient one. -/
theorem ResidueCoordinate.shift_commutator :
    ∃ v : B, U.value v = 1 ∧
      U.action (U.t : K)⁻¹ * U.action U.t - U.action U.t * U.action (U.t : K)⁻¹ =
        U.value.smulRight v := by
  let e : B := ⟨1,O.one_mem⟩
  let M := U.action (U.t : K)⁻¹ * U.action U.t - U.action U.t * U.action (U.t : K)⁻¹
  have inv (x : B) : U.action (U.t : K)⁻¹ (U.action U.t x) = x := by
    rw [action_apply,action_reg _ _ U.t.property,inv_mul_cancel_left₀ U.nz,U.project_fix]
  have vanish (x : B) : M (U.action U.t x) = 0 := by
    simp only [M,LinearMap.sub_apply,Module.End.mul_apply,inv,sub_self]
  refine ⟨M e,?_,?_⟩
  · let w := U.action (U.t : K)⁻¹ e
    have z : U.value (U.action U.t w) = 0 := by
      let a : O := ⟨_,w.property⟩
      have eq : (⟨_,(U.action U.t w).property⟩ : O) = U.t * a :=
        Subtype.ext (U.action_reg _ U.t.property w)
      change U.val _ = 0
      rw [eq,map_mul,U.van,zero_mul]
    have he : U.value e = 1 := U.val.map_one
    change U.value (U.action (U.t : K)⁻¹ (U.action U.t e) - U.action U.t w) = 1
    rw [inv,map_sub,z,sub_zero,he]
  · ext x
    obtain ⟨w,h⟩ := U.split ⟨_,x.property⟩
    let b : B := ⟨_,w.property⟩
    have eq : x = U.value x • e + U.action U.t b := by
      apply Subtype.ext
      change (x : K) = U.value x • (1 : K) + (U.action U.t b : K)
      rw [Algebra.smul_def,mul_one,U.action_reg _ U.t.property]
      exact h
    have hm : M x = U.value x • M e := by
      conv_lhs => rw [eq,map_add,map_smul,vanish,add_zero]
    exact congrArg Subtype.val hm

theorem ResidueCoordinate.simple_trace :
    U.compression.symbol (U.t : K)⁻¹ U.t = 1 := by
  obtain ⟨v,h,e⟩ := U.shift_commutator
  exact (congrArg (finiteTrace B) e).trans ((finiteTrace_rank_one _ _).trans h)

theorem ResidueCoordinate.pure_trace (n : ℕ) (c : ℂ) :
    U.compression.symbol (algebraMap ℂ K c / (U.t : K)^(n+1)) U.t =
      U.coefficient (algebraMap ℂ K c / (U.t : K)^(n+1)) := by
  rcases n with _|n
  · rw [zero_add,pow_one,U.coefficient_simple,div_eq_mul_inv,
      U.compression.scalar_left,U.simple_trace,mul_one]
  · rw [U.coefficient_higher _ _ (Nat.succ_ne_zero n),div_eq_mul_inv,← inv_pow,
      U.compression.scalar_left,U.compression.higher_pole _ U.nz n,mul_zero]

theorem ResidueCoordinate.trace_coordinate (a : K) :
    U.compression.symbol a U.t = U.coefficient a := by
  obtain ⟨n,h⟩ := U.clear a
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [U.coefficient_regular _ h,U.symbol_regular _ _ h U.t.property]
  | succ n ih =>
    obtain ⟨b,e⟩ := U.split ⟨_,h⟩
    let c := U.val ⟨_,h⟩
    have nt := U.nz
    have eq : a = algebraMap ℂ K c / (U.t : K)^(n+1) + (b : K) / (U.t : K)^n := by
      change (U.t : K)^(n+1) * a = algebraMap ℂ K c + U.t * (b : K) at e
      rw [← sub_eq_of_eq_add e,pow_succ']
      field_simp
      ring
    rw [eq,U.compression.add_left,map_add,U.pure_trace,ih _ (by
      rw [mul_div_cancel₀ _ (pow_ne_zero n nt)]; exact b.property)]

end Ericksen.AppendixJ
