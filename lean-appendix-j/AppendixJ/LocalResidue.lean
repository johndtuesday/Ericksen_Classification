import AppendixJ.PoleReduction

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)

noncomputable def ResidueCoordinate.coefficient : K →ₗ[ℂ] ℂ where
  toFun a := (U.expansion_exists a).choose
  map_add' a b := (U.expansion_exists _).choose_spec.unique
    ((U.expansion_exists a).choose_spec.add (U.expansion_exists b).choose_spec)
  map_smul' c a := (U.expansion_exists _).choose_spec.unique
    ((U.expansion_exists a).choose_spec.smul c)

theorem ResidueCoordinate.expansion (a : K) : U.Expansion a (U.coefficient a) :=
  (U.expansion_exists a).choose_spec

theorem ResidueCoordinate.coefficient_regular (a : K) (h : a ∈ O) : U.coefficient a = 0 :=
  (U.expansion a).unique (U.regular_term h)

theorem ResidueCoordinate.coefficient_exact (a : K) : U.coefficient (U.D a) = 0 :=
  (U.expansion _).unique (U.exact_term a)

theorem ResidueCoordinate.coefficient_simple (c : ℂ) :
    U.coefficient (algebraMap ℂ K c / (U.t : K)) = c :=
  (U.expansion _).unique (U.simple_term c)

theorem ResidueCoordinate.coefficient_higher (c : ℂ) (n : ℕ) (pos : n ≠ 0) :
    U.coefficient (algebraMap ℂ K c / (U.t : K)^(n+1)) = 0 :=
  (U.expansion _).unique (U.higher_term c n pos)

theorem ResidueCoordinate.coefficient_unit (u : O) (h : IsUnit u) :
    logValue U.D U.coefficient (u : K) = 0 := by
  obtain ⟨v,e⟩ := h.exists_right_inv
  have inv : (u : K)⁻¹ = (v : K) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)
  apply U.coefficient_regular
  rw [div_eq_mul_inv,inv]
  exact O.mul_mem (U.preserves _ u.property) v.property

theorem ResidueCoordinate.tests : LogTests U.t U.D U.coefficient := by
  refine ⟨U.localRing,?_,U.coefficient_unit⟩
  rw [logValue,U.normalized]
  simpa using U.coefficient_simple 1

/-- Change the coefficient of a form from evaluation on the common
derivation δ to evaluation on the coordinate derivative. -/
noncomputable def ResidueCoordinate.residue (δ : Derivation ℂ K K) : K →ₗ[ℂ] ℂ :=
  U.coefficient.comp ((LinearMap.mul ℂ K) (δ (U.t : K))⁻¹)

variable (δ : Derivation ℂ K K)

theorem ResidueCoordinate.residue_apply (a : K) :
    U.residue δ a = U.coefficient (a / δ (U.t : K)) := by
  change U.coefficient ((δ (U.t : K))⁻¹ * a) = _
  rw [div_eq_inv_mul]

theorem ResidueCoordinate.residue_regular (nz : δ (U.t : K) ≠ 0)
    (a : K) (h : a ∈ O) : U.residue δ (δ (U.t : K) * a) = 0 := by
  rw [U.residue_apply,mul_div_cancel_left₀ _ nz,U.coefficient_regular a h]

theorem ResidueCoordinate.residue_simple (nz : δ (U.t : K) ≠ 0) :
    logValue δ (U.residue δ) (U.t : K) = 1 := by
  rw [logValue,U.residue_apply,div_right_comm,div_self nz]
  simpa using U.coefficient_simple 1

theorem ResidueCoordinate.residue_exact (nz : δ (U.t : K) ≠ 0)
    (chain : ∀ a, δ a = δ (U.t : K) * U.D a) (a : K) : U.residue δ (δ a) = 0 := by
  rw [U.residue_apply,chain a,mul_div_cancel_left₀ _ nz,U.coefficient_exact]

/-- The residue is the only linear functional with these three rules.
The proof also gives independence of all choices in pole reduction. -/
theorem ResidueCoordinate.coefficient_unique (r : K →ₗ[ℂ] ℂ)
    (reg : ∀ a ∈ O, r a = 0) (exactD : ∀ a, r (U.D a) = 0)
    (simple : r (1 / (U.t : K)) = 1) : r = U.coefficient := by
  ext a
  obtain ⟨b,w,hw,e⟩ := U.expansion a
  have eq : algebraMap ℂ K (U.coefficient a) / (U.t : K) = U.coefficient a • (1 / (U.t : K)) := by
    rw [Algebra.smul_def,mul_one_div]
  conv_lhs => rw [e,eq,map_add,map_add,exactD,reg w hw,map_smul,simple]
  simp

end Ericksen.AppendixJ
