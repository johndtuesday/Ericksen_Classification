import Ericksen.PairedPhysicalRuledCharts
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Squared area of the parallelogram formed by the two leaf coordinate tangents. -/
def ruledGram (Y : V→V) (y : V) : ℝ :=
  metricEntry Y 2 2 y*metricEntry Y 1 1 y-metricEntry Y 2 1 y*metricEntry Y 1 2 y

/-- The geometric area is the positive square root of the leaf Gram determinant. -/
theorem ruled_area_eq_sqrt (Y : V→V) : ruledLeafArea Y=Real.sqrt ∘ ruledGram Y := by
  funext y
  have sym : metricEntry Y 1 2 y=metricEntry Y 2 1 y:=dotProduct_comm (pd 1 Y y) (pd 2 Y y)
  change Real.sqrt (_-(metricEntry Y 2 1 y)^2)=Real.sqrt (_-metricEntry Y 2 1 y*metricEntry Y 1 2 y)
  rw [sym,pow_two];rfl

/-- The Gram entries and determinant are C¹ on a C² coordinate patch. -/
theorem ruled_gram_regular {Y : V→V} {z : V} (sy : ContDiffAt ℝ 2 Y z) :
    (∀ i j,ContDiffAt ℝ 1 (metricEntry Y i j) z) ∧ ContDiffAt ℝ 1 (ruledGram Y) z := by
  have ent (i j : Fin 3) : ContDiffAt ℝ 1 (metricEntry Y i j) z:=by
    have d (i a : Fin 3):=(ContinuousLinearMap.proj a : V→L[ℝ]ℝ).contDiff.contDiffAt.comp z (normal_pd_regular (k:=1) sy i)
    have term (a : Fin 3):=(d i a).mul (d j a)
    change ContDiffAt ℝ 1 (fun y=>dot (pd i Y y) (pd j Y y)) z
    simpa only [dot,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)
  exact ⟨ent,((ent 2 2).mul (ent 1 1)).sub ((ent 2 1).mul (ent 1 2))⟩

/-- Jacobi's area formula in an arbitrary immersed normal chart, before
taking a square root. The leaf coordinates may be oblique. -/
theorem ruled_gram_clock {Y N : V→V} {H : V→ℝ} {z : V}
    (sy : ContDiffAt ℝ 2 Y z) (dn : DifferentiableAt ℝ N z) (dh : DifferentiableAt ℝ H z)
    (ch : normalChart Y N H z) (inj : Function.Injective (fderiv ℝ Y z)) :
    pd 0 (ruledGram Y) z=2*H z*(shapeColumn Y N 1 z 1+shapeColumn Y N 2 z 2)*ruledGram Y z := by
  let g:=metricEntry Y
  let S:=shapeColumn Y N
  have d (i j : Fin 3):=((ruled_gram_regular sy).1 i j).differentiableAt (by decide)
  have prod (i j a b : Fin 3) :
      pd 0 (fun w=>g i j w*g a b w) z=g i j z*pd 0 (g a b) z+g a b z*pd 0 (g i j) z :=
    DFunLike.congr_fun ((d i j).hasFDerivAt.mul (d a b).hasFDerivAt).fderiv _
  have rate (i j : Fin 3) (hi : i≠0) (hj : j≠0) : pd 0 (g i j) z=H z*((S i z 1*g 1 j z+S i z 2*g 2 j z)+(S j z 1*g 1 i z+S j z 2*g 2 i z)):=by
    rw [←shape_column_metric dn ch inj,←shape_column_metric dn ch inj,←(normal_second_form sy dn ch hi hj).2,normal_leaf_metric_rate sy dn dh ch hi hj];ring
  have dif:=((d 2 2).mul (d 1 1)).hasFDerivAt.sub ((d 2 1).mul (d 1 2)).hasFDerivAt
  have h : pd 0 (ruledGram Y) z=pd 0 (fun w=>g 2 2 w*g 1 1 w) z-pd 0 (fun w=>g 2 1 w*g 1 2 w) z:=DFunLike.congr_fun dif.fderiv _
  rw [h,prod,prod,rate 1 1 (by decide) (by decide),rate 2 2 (by decide) (by decide),rate 1 2 (by decide) (by decide),rate 2 1 (by decide) (by decide)]
  change _=2*H z*(S 1 z 1+S 2 z 2)*(g 2 2 z*g 1 1 z-g 2 1 z*g 1 2 z)
  rw [show g 1 2 z=g 2 1 z from dotProduct_comm (pd 1 Y z) (pd 2 Y z)]; ring

/-- At positive area the logarithmic clock derivative is the lapse times
the mixed shape trace in the same coordinate basis. -/
theorem ruled_area_clock_trace {Y N : V→V} {H : V→ℝ} {z : V}
    (sy : ContDiffAt ℝ 2 Y z) (dn : DifferentiableAt ℝ N z) (dh : DifferentiableAt ℝ H z)
    (ch : normalChart Y N H z) (inj : Function.Injective (fderiv ℝ Y z)) (pos : 0<ruledGram Y z) :
    DifferentiableAt ℝ (ruledLeafArea Y) z ∧
      pd 0 (Real.log ∘ ruledLeafArea Y) z=H z*(shapeColumn Y N 1 z 1+shapeColumn Y N 2 z 2) := by
  have dg:=((ruled_gram_regular sy).2.differentiableAt (by decide)).hasFDerivAt
  have da:=(Real.hasDerivAt_sqrt pos.ne').comp_hasFDerivAt z dg
  have dl:=(Real.hasDerivAt_log (Real.sqrt_pos.mpr pos).ne').comp_hasFDerivAt z da
  rw [ruled_area_eq_sqrt]
  refine ⟨da.differentiableAt,?_⟩
  change fderiv ℝ (Real.log ∘ Real.sqrt ∘ ruledGram Y) z (basisVector 0)=_
  rw [dl.fderiv]
  change (Real.sqrt (ruledGram Y z))⁻¹*((1/(2*Real.sqrt (ruledGram Y z)))*pd 0 (ruledGram Y) z)=_
  rw [ruled_gram_clock sy dn dh ch inj]
  field_simp [(Real.sqrt_pos.mpr pos).ne']
  rw [show Real.sqrt (ruledGram Y z)*(2*Real.sqrt (ruledGram Y z))=2*ruledGram Y z by nlinarith only [Real.sq_sqrt pos.le]];ring

end
end Ericksen.Repeated
