import Ericksen.VolterraPaths
import Ericksen.BracketDevelopment

namespace Ericksen.Frame
noncomputable section
open Set Metric Topology Filter Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalArc (S : V → E) (x : V) : Arc E := by
  classical
  exact if h : Continuous (fun t : UnitTime => S (t.val • x)) then ⟨_,h⟩ else constantArc (S 0)

private theorem segment_norm (t : UnitTime) (x : V) : ‖t.val • x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

theorem physicalArc_tendsto {S : V → E} (ct : ContinuousAt S 0) :
    Tendsto (physicalArc S) (𝓝 0) (𝓝 (constantArc (S 0))) := by
  rw [Metric.tendsto_nhds]; intro ε pos
  obtain ⟨r,pr,bd⟩ := Metric.continuousAt_iff.mp ct ε pos
  filter_upwards [ball_mem_nhds (0:V) pr] with x hx
  rw [dist_eq_norm]; apply (ContinuousMap.norm_lt_iff _ pos).2
  intro t; classical
  by_cases h : Continuous (fun t : UnitTime => S (t.val • x))
  · change ‖physicalArc S x t-S 0‖<ε
    rw [physicalArc,dif_pos h,← dist_eq_norm]
    apply bd; simpa only [dist_zero_right] using (segment_norm t x).trans_lt (by simpa using hx)
  · simp [physicalArc,h,pos]

theorem physicalArc_equation [CompleteSpace E] (G : Fin 3 → E → E) (A : (i : Fin 3) → AnalyticArcLift (G i))
    (S : V → E) (law : ∀ᶠ y in 𝓝 (0:V), spatialLaw G S y) :
    ∀ᶠ x in 𝓝 (0:V), physicalArc S x-∑ i,x i • volterra ((A i).act (physicalArc S x))=constantArc (S 0) ∧
      physicalArc S x ⟨1,by norm_num,le_rfl⟩ = S x := by
  obtain ⟨r,pr,bd⟩ := Metric.mem_nhds_iff.mp law
  filter_upwards [ball_mem_nhds (0:V) pr] with x hx
  have near (t : UnitTime) : spatialLaw G S (t.val • x) := bd (by
    simpa only [mem_ball,dist_zero_right] using (segment_norm t x).trans_lt (by simpa using hx))
  let L (s : ℝ) := S (s • x)
  have deriv (t : UnitTime) : HasDerivAt L (∑ i,x i • G i (S (t.val • x))) t.val := by
    have du : x=∑ i,x i • basisVector i := by funext j; simp [basisVector]
    have rhs : fderiv ℝ S (t.val • x) x=∑ i,x i • G i (S (t.val • x)) := by
      calc
        _ = fderiv ℝ S (t.val • x) (∑ i,x i • basisVector i) := congrArg _ du
        _ = _ := by simp only [map_sum,map_smul,(near t).2]
    rw [← rhs]; exact (near t).1.hasFDerivAt.comp_hasDerivAt _ (by simpa using ((hasDerivAt_id (t.val : ℝ)).smul_const x))
  have ct : Continuous (fun t : UnitTime => S (t.val • x)) :=
    continuous_iff_continuousAt.mpr fun t => (deriv t).continuousAt.comp continuous_subtype_val.continuousAt
  have eval (t : UnitTime) : physicalArc S x t = L t.val := by simp [physicalArc,ct,L]
  refine ⟨?_,by simpa [L] using eval ⟨1,by norm_num,le_rfl⟩⟩
  ext t
  let f (i : Fin 3) (s : ℝ) := (A i).act (physicalArc S x) (clampTime s)
  have cf (i) : Continuous (f i) := ((A i).act _).continuous.comp continuous_projIcc
  have ider (s : ℝ) (hs : s∈uIcc 0 t.val) : HasDerivAt L (∑ i,x i • f i s) s := by
    rw [uIcc_of_le t.2.1] at hs
    let a : UnitTime := ⟨s,hs.1,hs.2.trans t.2.2⟩
    have proj : clampTime s=a := projIcc_of_mem zero_le_one a.2
    simpa only [f,proj,AnalyticArcLift.eval,eval,L] using deriv a
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt ider
    ((continuous_finset_sum _ fun i _ => (cf i).const_smul (x i)).intervalIntegrable ..)
  rw [intervalIntegral.integral_finset_sum (fun i _ => ((cf i).const_smul (x i)).intervalIntegrable ..)] at eq
  simp_rw [intervalIntegral.integral_smul] at eq
  change physicalArc S x t - (∑ i,x i • volterra ((A i).act (physicalArc S x))) t = S 0
  rw [eval,ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply,volterra_apply]
  change L t.val-(∑ i, x i • ∫ s in (0:ℝ)..t.val, f i s)=_
  rw [eq]; simp [L]
end
end Ericksen.Frame
