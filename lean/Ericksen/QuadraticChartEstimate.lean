import Ericksen.RadialWeightResolvent
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Asymptotics
variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform order in the norm of the full parameter, at the origin. -/
def jetOrder (f : D → E) (n : ℕ) : Prop := f =O[𝓝 0] fun v => ‖v‖^n

theorem jetOrder_linear (J : D →L[ℝ] E) : jetOrder J 1 := by
  apply isBigO_iff.mpr
  exact ⟨‖J‖, Eventually.of_forall fun v => by simpa using J.le_opNorm v⟩

theorem jetOrder_weaken {f : D → E} {m n : ℕ} (h : jetOrder f n) (le : m≤n) : jetOrder f m := by
  apply h.trans (isBigO_iff.mpr ⟨1,?_⟩)
  filter_upwards [Metric.ball_mem_nhds (0:D) zero_lt_one] with v hv
  have small : ‖v‖≤1 := (by simpa [Metric.mem_ball] using hv : ‖v‖<1).le
  simpa using pow_le_pow_of_le_one (norm_nonneg v) small le

theorem jetOrder_bilinear (H : E →L[ℝ] F →L[ℝ] G) {a : D → E} {b : D → F}
    {m n : ℕ} (ha : jetOrder a m) (hb : jetOrder b n) : jetOrder (fun v => H (a v) (b v)) (m+n) := by
  obtain ⟨C,hC,ac⟩ := IsBigO.exists_pos ha
  obtain ⟨K,hK,bc⟩ := IsBigO.exists_pos hb
  apply isBigO_iff.mpr
  refine ⟨‖H‖*C*K,?_⟩
  filter_upwards [ac.bound,bc.bound] with v av bv
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at av bv ⊢
  calc
    _ ≤ ‖H‖*‖a v‖*‖b v‖ := H.le_opNorm₂ _ _
    _ ≤ ‖H‖*(C*‖v‖^m)*(K*‖v‖^n) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- A bilinear representative of the second power-series coefficient; only its diagonal is used. -/
def quadraticCoefficient (p : FormalMultilinearSeries ℝ E E) : E →L[ℝ] E →L[ℝ] E :=
  (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap.comp (p 2).curryLeft

theorem quadraticCoefficient_diag (p : FormalMultilinearSeries ℝ E E) (u : E) :
    quadraticCoefficient p u u=p 2 (fun _ => u) := by
  change p 2 (Fin.cons u (Fin.snoc 0 u))=_
  congr 1; funext i; fin_cases i <;> rfl

theorem analytic_quadratic_expansion {R : E → E} (ha : AnalyticAt ℝ R 0) (hz : R 0=0) :
    ∃ H : E →L[ℝ] E →L[ℝ] E, jetOrder (fun u => R u-(fderiv ℝ R 0 u+H u u)) 3 := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨quadraticCoefficient p,?_⟩
  have one (u : E) : p 1 (fun _ => u)=fderiv ℝ R 0 u := by
    rw [hp.hasFDerivAt.fderiv]
    change _ = p 1 (Fin.snoc 0 u)
    rfl
  have calcSum (u : E) : p.partialSum 3 u=fderiv ℝ R 0 u+quadraticCoefficient p u u := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero, hz, one,
      quadraticCoefficient_diag]
  simpa [jetOrder,calcSum] using hp.isBigO_sub_partialSum_pow 3

def jetChart (J : D →L[ℝ] E) (P : D →L[ℝ] D →L[ℝ] E) (v : D) := J v+P v v

theorem jetChart_analytic (J : D →L[ℝ] E) (P : D →L[ℝ] D →L[ℝ] E) (v : D) :
    AnalyticAt ℝ (jetChart J P) v := by
  exact (J.analyticAt v).add ((P.analyticAt_bilinear (v,v)).comp (f := fun u : D => (u,u)) (analyticAt_id.prod analyticAt_id))

theorem jetChart_derivative (J : D →L[ℝ] E) (P : D →L[ℝ] D →L[ℝ] E) (v w : D) :
    fderiv ℝ (jetChart J P) v w=J w+P v w+P w v := by
  have h := J.hasFDerivAt.add (P.hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v))
  change fderiv ℝ (fun y => J y+P y y) v w=_
  simp only [id_eq] at h
  rw [h.fderiv]
  change J w+(P v w+P w v)=_
  abel

/-- Quadratic homological cancellation implies a uniform cubic defect for the actual field. -/
theorem quadratic_chart_defect (R : E → E) (A : E →L[ℝ] E) (H : E →L[ℝ] E →L[ℝ] E)
    (J : D →L[ℝ] E) (P : D →L[ℝ] D →L[ℝ] E) (L : D →L[ℝ] D) (N : D →L[ℝ] D →L[ℝ] D)
    (taylor : jetOrder (fun u => R u-(A u+H u u)) 3) (linear : ∀ v,J (L v)=A (J v))
    (quadratic : ∀ v,J (N v v)+P v (L v)+P (L v) v=A (P v v)+H (J v) (J v)) :
    jetOrder (fun v => fderiv ℝ (jetChart J P) v (L v+N v v)-R (jetChart J P v)) 3 := by
  have id1 : jetOrder (fun v : D => v) 1 := jetOrder_linear (ContinuousLinearMap.id ℝ D)
  have pp := jetOrder_bilinear P id1 id1
  have nn := jetOrder_bilinear N id1 id1
  have jj := jetOrder_linear J
  have ff : jetOrder (jetChart J P) 1 := jj.add (jetOrder_weaken pp (by decide))
  have cont : Tendsto (jetChart J P) (𝓝 0) (𝓝 0) := by
    simpa [jetChart] using (jetChart_analytic J P 0).continuousAt.tendsto
  have rem : jetOrder (fun v => R (jetChart J P v)-(A (jetChart J P v)+H (jetChart J P v) (jetChart J P v))) 3 := by
    apply (taylor.comp_tendsto cont).trans
    simpa [jetOrder] using (ff.norm_left.pow 3)
  have a := jetOrder_bilinear P id1 nn
  have b := jetOrder_bilinear P nn id1
  have c := jetOrder_bilinear H jj pp
  have d := jetOrder_bilinear H pp jj
  have e := jetOrder_weaken (jetOrder_bilinear H pp pp) (m:=3) (by decide)
  apply (((((a.add b).sub c).sub d).sub e).sub rem).congr_left
  intro v
  simp only [jetChart_derivative,jetChart,map_add,ContinuousLinearMap.add_apply,Pi.sub_apply,Pi.add_apply]
  rw [linear]
  have q := quadratic v
  abel_nf at q ⊢
  linear_combination (norm := abel) -q
end
end Ericksen.Plane.CylinderModes
