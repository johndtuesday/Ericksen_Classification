import Ericksen.CutoffFlowEstimates
import Ericksen.VolterraPaths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MeasureTheory Frame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {K : Set E} {V : E → E}

/-- The trajectory on the unit interval, run at signed speed t. It depends
continuously on time and starting state in the supremum norm. -/
def scaledCutoffPath (W : CompactFieldCutoff K V) : C(ℝ × E,Arc E) :=
  (⟨fun p : (ℝ × E) × Icc (0:ℝ) 1 => cutoffFlow W (p.1.1*(p.2:ℝ),p.1.2),
    (cutoff_flow_continuous W).comp (by fun_prop)⟩ : C((ℝ × E) × Icc (0:ℝ) 1,E)).curry

theorem scaled_cutoff_path_zero (W : CompactFieldCutoff K V) (x : E) :
    scaledCutoffPath W (0,x) = constantArc x := by
  ext s
  change cutoffFlow W (0*(s:ℝ),x) = x
  rw [zero_mul,cutoff_flow_zero]

/-- The rescaled trajectory obeys a single integral equation for positive,
zero and negative time. -/
theorem scaled_cutoff_path_integral (W : CompactFieldCutoff K V) (t : ℝ) (x : E) :
    let F : C(E,E) := ⟨W.field,W.smooth.continuous⟩
    scaledCutoffPath W (t,x) = constantArc x + t • volterra (F.comp (scaledCutoffPath W (t,x))) := by
  intro F
  ext s
  let q (a : ℝ) := cutoffFlow W (t*a,x)
  have der (a : ℝ) : HasDerivAt q (t • W.field (q a)) a := by
    simpa [q,Function.comp_def] using (cutoff_flow_time_derivative W (t*a) x).scomp a ((hasDerivAt_id a).const_mul t)
  have ce : Continuous (fun a => t • W.field (q a)) :=
    (W.smooth.continuous.comp (continuous_iff_continuousAt.mpr fun a => (der a).continuousAt)).const_smul t
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (s:ℝ)) (fun a _ => der a)
    (ce.intervalIntegrable ..)
  have eq : (∫ a in (0:ℝ)..s.val,F.comp (scaledCutoffPath W (t,x)) (clampTime a)) =
      ∫ a in (0:ℝ)..s.val,W.field (q a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le s.2.1] at ha
    change W.field (cutoffFlow W (t*(projIcc 0 1 zero_le_one a : ℝ),x)) = _
    rw [projIcc_of_mem zero_le_one (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1,ha.2.trans s.2.2⟩)]
  change q s = x + t • (∫ a in (0:ℝ)..s.val,F.comp (scaledCutoffPath W (t,x)) (clampTime a))
  rw [eq,← intervalIntegral.integral_smul,ft,show q 0=x by simp [q,cutoff_flow_zero]]
  abel

end
end Ericksen.Plane
