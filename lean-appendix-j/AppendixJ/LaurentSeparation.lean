import AppendixJ.ScaleFaces

set_option maxHeartbeats 2000000
namespace Ericksen.AppendixJ
open MvPolynomial

variable {E : Type} [Field E] [Algebra ℂ E] {m : ℕ}
local notation "I" => Fin m

noncomputable def laurentValue (t : I → E) (n : I → ℤ) : E :=
  ∏ i, t i ^ n i

def awayFromConstant (t : I → E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun n : {n : I → ℤ // n ≠ 0} => laurentValue t n.val)

theorem evaluate_power_product (t : I → E) (d : I →₀ ℕ) :
    aeval t (monomial d (1 : ℂ)) = ∏ i, t i ^ d i := by
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- Clear all negative exponents with one monomial. The coefficient
of this monomial distinguishes the constant from every shifted term. -/
theorem laurent_constant_separated {t : I → E} (ht : AlgebraicIndependent ℂ t) :
    1 ∉ awayFromConstant t := by
  classical
  intro h
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let N := {n : I → ℤ // n ≠ 0}
  let d : I →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => ∑ n ∈ c.support, (n.val i).natAbs)
  let e : N → I →₀ ℕ := fun n => Finsupp.equivFunOnFinite.symm
    (fun i => ((d i : ℤ) + n.val i).toNat)
  have shift (n : N) (hn : n ∈ c.support) (i : I) :
      (e n i : ℤ) = (d i : ℤ) + n.val i := by
    have le : (n.val i).natAbs ≤ d i :=
      Finset.single_le_sum (f := fun u : N => (u.val i).natAbs) (fun _ _ => Nat.zero_le _) hn
    simp only [e,Finsupp.equivFunOnFinite_symm_apply_toFun]
    omega
  have diff (n : N) (hn : n ∈ c.support) : e n ≠ d := by
    intro same
    apply n.property
    funext i
    have eq := shift n hn i
    rw [same] at eq
    exact (add_eq_left.mp eq.symm)
  have val (n : N) (hn : n ∈ c.support) :
      aeval t (monomial (e n) (1 : ℂ)) =
        (∏ i, t i ^ d i) * laurentValue t n.val := by
    rw [evaluate_power_product,laurentValue,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast,shift n hn,zpow_add₀ (ht.ne_zero i),zpow_natCast]
  change ∑ n ∈ c.support, c n • laurentValue t n.val = 1 at hc
  have eq : ∑ n ∈ c.support, c n • monomial (e n) (1 : ℂ) = monomial d (1 : ℂ) := by
    apply ht
    rw [map_sum,evaluate_power_product]
    calc
      _ = (∏ i, t i ^ d i) * ∑ n ∈ c.support, c n • laurentValue t n.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [map_smul,val n hn,mul_smul_comm]
      _ = _ := by rw [hc,mul_one]
  have zero := congrArg (coeff d) eq
  rw [coeff_sum,Finset.sum_eq_zero,coeff_monomial,if_pos rfl] at zero
  · exact zero_ne_one zero
  · intro n hn
    rw [coeff_smul,coeff_monomial,if_neg (diff n hn),smul_zero]

end Ericksen.AppendixJ
