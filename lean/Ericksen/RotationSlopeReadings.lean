import Ericksen.RotationGermLimit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Divergence scales once under a change of spatial length. Dividing
the velocity by the same radius preserves the marked force contraction. -/
theorem radius_force_contraction {T S : V → Mat} (p v : V) {r : ℝ} (hr : r≠0)
    (eq : S =ᶠ[𝓝 (0:V)] T ∘ undilate p r)
    (reg : ∀ i j,DifferentiableAt ℝ (fun x => T x i j) p) :
    forceForm S 0 (r⁻¹ • v)=dot (divergence T p) v := by
  have der : HasFDerivAt (undilate p r) (r • ContinuousLinearMap.id ℝ V) 0 :=
    ((hasFDerivAt_id (0:V)).const_smul r).const_add p
  have row (i j : Fin 3) : partialD j (fun x => S x i j) 0=r*partialD j (fun x => T x i j) p := by
    have ge : (fun x => S x i j) =ᶠ[𝓝 (0:V)] (fun x => T x i j) ∘ undilate p r :=
      eq.mono fun _ e => congrFun (congrFun e i) j
    have dd := ((show DifferentiableAt ℝ (fun x => T x i j) (undilate p r 0) by
      simpa [undilate] using reg i j).hasFDerivAt.comp 0 der).fderiv
    simp only [partialD,ge.fderiv_eq,dd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,undilate,smul_zero,add_zero]
  have div : divergence S 0=r • divergence T p := by
    funext i
    change (∑ j,partialD j (fun x => S x i j) 0)=r*∑ j,partialD j (fun x => T x i j) p
    simp_rw [row,Finset.mul_sum]
  rw [forceForm_eval,div]
  change dotProduct (r • divergence T p) (r⁻¹ • v)=_
  rw [smul_dotProduct,dotProduct_smul,smul_smul,mul_inv_cancel₀ hr,one_smul]
  rfl

/-- Evaluate the two analytic force forms of the normalized ruler at
the rescaled target velocity. They give the original material and inverse
longitudinal forces, respectively, including their signs. -/
theorem radius_mark_slopes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) {r : ℝ} (pr : 0<r) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    let X := radiusRulers f r 0
    let v := r⁻¹ • t.field f.point
    stateForm d (stateStrain d) X v=forceSlope (placed f.chart) s f.chart.base.coords ∧
    stateForm d (fun X => (stateStrain d X).adjugate) X v=forceSlope (inverseCoord f.chart) t f.point := by
  have law := (radius_ruler_mark f pr pos inj).2.2.self_of_nhds
  have eq := (radius_ruler_strain f pr pos inj).mono fun _ h => h.2.1
  have mem := f.chart.mapsTo _ f.chart.hasBase
  constructor
  · rw [state_form_eq_force (fun i j => (strain_entries_analytic d i j).1) law]
    exact (radius_force_contraction (T:=spatialB f.chart) (S:=stateStrain d ∘ radiusRulers f r) f.point (t.field f.point) pr.ne' eq (fun i j =>
      (strain_entries_smooth _ _ mem i j).1.differentiableAt (by simp))).trans
      (forward_slope_in_target f s t push).self_of_nhds
  · rw [state_form_eq_force (fun i j => (strain_entries_analytic d i j).2) law]
    have scale := radius_force_contraction (T:=fun y => (spatialB f.chart y).adjugate) (S:=(fun X => (stateStrain d X).adjugate) ∘ radiusRulers f r) f.point (t.field f.point)
      pr.ne' (eq.mono fun _ e => congrArg adjugate e) (fun i j =>
      (strain_entries_smooth _ _ mem i j).2.differentiableAt (by simp))
    exact scale.trans (congrArg (fun w => dot w (t.field f.point))
      (divergence_of_germ (inverse_gram_strain_germ f.chart f.inc.1)).symm)

/-- Both the marked state and the physical velocity may vary when taking a
limit of a trial stress contraction. Only entrywise analyticity is required. -/
theorem marked_state_force_limit {d : V} {B : RulerData → Mat}
    (reg : ∀ i j,AnalyticOnNhd ℝ (fun X => B X i j) univ)
    {X : ℕ → RulerData} {v : ℕ → V} {Y : RulerData} {w : V} {k : ℝ}
    (lim : Tendsto X atTop (𝓝 Y)) (vel : Tendsto v atTop (𝓝 w))
    (eq : ∀ n,stateForm d B (X n) (v n)=k) : stateForm d B Y w=k := by
  have cv := ((ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).analyticAt_bilinear (stateForm d B Y,w)).continuousAt.tendsto.comp
    (((state_form_analytic d reg _ trivial).continuousAt.tendsto.comp lim).prodMk_nhds vel)
  exact tendsto_nhds_unique cv (tendsto_const_nhds.congr fun n => (eq n).symm)

end
end Ericksen.Plane
