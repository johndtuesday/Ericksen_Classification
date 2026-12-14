import AppendixJ.PivotSeed

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Jet Section TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 280000

def small : Ideal (Poly 17) := cuts ⊔ vars 17^2
def zed (i : Fin 17) : vars 17 := ⟨X i,Ideal.subset_span (Set.mem_range_self i)⟩

def includeVars : vars 17 →ₗ[ℂ] (Poly 17 ⧸ small) :=
  (Ideal.Quotient.mkₐ ℂ small).toLinearMap.comp ((vars 17).subtype.restrictScalars ℂ)

theorem square_zero (x y : vars 17) : includeVars x * includeVars y = 0 := by
  change Ideal.Quotient.mk small x.val * Ideal.Quotient.mk small y.val = 0
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  apply (show vars 17^2 ≤ small from le_sup_right)
  rw [pow_two]
  exact Ideal.mul_mem_mul x.property y.property

def realize : TrivSqZeroExt ℂ (vars 17) →ₐ[ℂ] (Poly 17 ⧸ small) :=
  liftEquivOfComm ⟨includeVars,square_zero⟩

theorem realize_inr (z : vars 17) : realize (inr z) = includeVars z := by
  change Algebra.ofId ℂ (Poly 17 ⧸ small) 0 + includeVars z = _
  rw [map_zero,zero_add]

theorem realize_inc (i : Fin 17) :
    realize (inc zed i) = Ideal.Quotient.mk small (X i) := by
  rw [inc,realize_inr,mask]
  split_ifs with h
  · rw [map_zero,eq_comm,Ideal.Quotient.eq_zero_iff_mem]
    apply (show cuts ≤ small from le_sup_left)
    apply Ideal.subset_span
    rcases h with rfl|rfl|rfl <;> simp
  · rfl

theorem realize_eval (p : Poly 17) :
    realize (aeval (inc zed) p) = Ideal.Quotient.mk small p := by
  have f : realize.comp (aeval (R := ℂ) (inc zed)) = Ideal.Quotient.mkₐ ℂ small := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact realize_inc i
  exact DFunLike.congr_fun f p

/-- Unconditional comparison of the actual zeroth ambient equation
with its linear form on the slice. -/
theorem row_zero {s u : ℝ} (a : ℂ) (spec : Angle.Simple s u) :
    C (weights (ratio s u) 0)*raw s u a (selected 0) -
      profile (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C u) X 0 ∈ small := by
  change C 1 * raw s u a 0 - (-4*first (C a) (C (gap s u)) X) ∈ small
  rw [map_one,one_mul,← Ideal.Quotient.eq,← realize_eval (raw s u a 0),on_seed a spec, map_smul,
    realize_inr]
  have h (i : Fin 17) : includeVars (zed i) = Ideal.Quotient.mk small (X i) := rfl
  simp only [map_add,map_smul,h,first,Algebra.smul_def,map_neg,map_ofNat,map_mul,map_pow]
  rfl

/-- Six scalar Taylor comparisons remain after the first seed. -/
def Remaining (s u : ℝ) (a : ℂ) : Prop :=
  ∀ i : Fin 7, i ≠ 0 → C (weights (ratio s u) i)*raw s u a (selected i) -
    profile (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C u) X i ∈ small

theorem complete_trace {s u : ℝ} {a : ℂ} (spec : Angle.Simple s u)
    (data : Remaining s u a) : Trace s u a := by
  intro i
  by_cases h : i = 0
  · subst i; exact row_zero a spec
  exact data i h

end
end Ericksen.AppendixJ.Pivot
