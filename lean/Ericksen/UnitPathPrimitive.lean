import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory
noncomputable section

/-- The Banach algebra of continuous real functions on the fixed integration
interval. Its norm controls the entire parameter segment at once. -/
abbrev NetPath := C(unitInterval, ℝ)

/-- Extend a continuous path constantly beyond each endpoint. -/
def netPathExtend (u : NetPath) (s : ℝ) : ℝ := u (Set.projIcc 0 1 zero_le_one s)

/-- Integration from zero is a bounded linear endomorphism of the path space,
with norm at most one in the uniform norm. -/
def netPrimitive : NetPath →L[ℝ] NetPath := by
  have ct (u : NetPath) : Continuous (netPathExtend u) := u.continuous.comp continuous_projIcc
  let I (u : NetPath) : NetPath := ⟨fun t=>∫ s in (0:ℝ)..t.val,netPathExtend u s,
    (intervalIntegral.continuous_primitive (fun a b=>(ct u).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
  let A : NetPath →ₗ[ℝ] NetPath := {
    toFun := I
    map_add' := by
      intro u v; ext t
      exact intervalIntegral.integral_add ((ct u).intervalIntegrable _ _) ((ct v).intervalIntegrable _ _)
    map_smul' := by
      intro c u; ext t
      exact intervalIntegral.integral_const_mul c (netPathExtend u) }
  exact A.mkContinuous 1 fun u=>by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t.val)
      (fun x _=>u.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x))
    exact h.trans (by rw [sub_zero,abs_of_nonneg t.property.1]; exact mul_le_of_le_one_right (norm_nonneg _) t.property.2)

/-- At a specified time the bounded primitive is the usual real interval integral. -/
theorem net_primitive_apply (u : NetPath) (t : unitInterval) :
    netPrimitive u t=∫ s in (0:ℝ)..t.val,netPathExtend u s := rfl
end
end Ericksen.OneTwist
