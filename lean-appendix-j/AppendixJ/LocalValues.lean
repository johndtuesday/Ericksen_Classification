import AppendixJ.ResidueBlocks

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)

/-- Evaluation without repeated casts between a subring and its field. -/
def ResidueCoordinate.AtValue (a : K) (c : ℂ) : Prop :=
  ∃ h : a ∈ O, U.val ⟨a,h⟩ = c

theorem ResidueCoordinate.at_const (c : ℂ) : U.AtValue (algebraMap ℂ K c) c :=
  ⟨U.scalar c,U.fixes c⟩

theorem ResidueCoordinate.at_one : U.AtValue 1 1 := ⟨O.one_mem,U.val.map_one⟩
theorem ResidueCoordinate.at_zero : U.AtValue 0 0 := ⟨O.zero_mem,U.val.map_zero⟩

variable {U} {a b : K} {c d : ℂ}
theorem ResidueCoordinate.AtValue.mem (h : U.AtValue a c) : a ∈ O := h.choose

theorem ResidueCoordinate.AtValue.add (h : U.AtValue a c) (k : U.AtValue b d) :
    U.AtValue (a+b) (c+d) :=
  ⟨O.add_mem h.mem k.mem,(U.val.map_add ⟨_,h.mem⟩ ⟨_,k.mem⟩).trans
    (congrArg₂ (· + ·) h.choose_spec k.choose_spec)⟩

theorem ResidueCoordinate.AtValue.sub (h : U.AtValue a c) (k : U.AtValue b d) :
    U.AtValue (a-b) (c-d) :=
  ⟨O.sub_mem h.mem k.mem,(U.val.map_sub ⟨_,h.mem⟩ ⟨_,k.mem⟩).trans
    (congrArg₂ (· - ·) h.choose_spec k.choose_spec)⟩

theorem ResidueCoordinate.AtValue.mul (h : U.AtValue a c) (k : U.AtValue b d) :
    U.AtValue (a*b) (c*d) :=
  ⟨O.mul_mem h.mem k.mem,(U.val.map_mul ⟨_,h.mem⟩ ⟨_,k.mem⟩).trans
    (congrArg₂ (· * ·) h.choose_spec k.choose_spec)⟩

theorem ResidueCoordinate.AtValue.pow (h : U.AtValue a c) (n : ℕ) :
    U.AtValue (a^n) (c^n) :=
  ⟨O.pow_mem h.mem n,(map_pow U.val ⟨_,h.mem⟩ n).trans (congrArg (· ^ n) h.choose_spec)⟩

theorem ResidueCoordinate.AtValue.inv (h : U.AtValue a c) (nz : c ≠ 0) :
    U.AtValue a⁻¹ c⁻¹ := by
  obtain ⟨w,e⟩ := (U.unit ⟨_,h.mem⟩ (h.choose_spec.symm ▸ nz)).exists_right_inv
  have m : a⁻¹ = (w : K) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)
  rw [m]
  refine ⟨w.property,(inv_eq_of_mul_eq_one_right ?_).symm⟩
  exact (congrArg (· * U.val w) h.choose_spec.symm).trans
    ((map_mul U.val _ _).symm.trans ((congrArg U.val e).trans U.val.map_one))

theorem ResidueCoordinate.AtValue.div (h : U.AtValue a c) (k : U.AtValue b d) (nz : d ≠ 0) :
    U.AtValue (a/b) (c/d) := by rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul (k.inv nz)

theorem ResidueCoordinate.AtValue.nonzero (h : U.AtValue a c) (nz : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact nz (h.choose_spec.symm.trans U.val.map_zero)

theorem ResidueCoordinate.AtValue.zero_of_not_inv (h : U.AtValue a c) (n : a⁻¹ ∉ O) :
    c = 0 := Classical.byContradiction fun e => n (h.inv e).mem

variable (U)
theorem ResidueCoordinate.pole_inverse (n : a ∉ O) : U.AtValue a⁻¹ 0 := by
  have nz : a ≠ 0 := fun e => n (e.symm ▸ O.zero_mem)
  have h := (U.localRing.dichotomy a nz).resolve_left n
  have k : U.AtValue a⁻¹ (U.val ⟨_,h⟩) := ⟨h,rfl⟩
  exact k.zero_of_not_inv (by rwa [inv_inv]) ▸ k

/-- An arbitrary zero, raised to a sufficiently high power, absorbs any pole. -/
theorem ResidueCoordinate.absorb {u : K} (h : U.AtValue u 0) (a : K) :
    ∃ m : ℕ, ∀ n ≥ m, u^n * a ∈ O := by
  obtain ⟨w,e⟩ := U.divide_zero ⟨_,h.mem⟩ h.choose_spec
  obtain ⟨m,p⟩ := U.clear a
  refine ⟨m,fun n le => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,mul_comm (u^m),mul_assoc]
  apply O.mul_mem (O.pow_mem h.mem k)
  change u = U.t * (w : K) at e
  rw [e,mul_pow,mul_comm ((U.t : K)^m),mul_assoc]
  exact O.mul_mem (O.pow_mem w.property m) p

end Ericksen.AppendixJ
