import Ericksen.MismatchPrincipalDirection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The forward work in §I.4.3 in terms of the original source trace
force and the physical DF Z, using only unit-section placement and trace data. -/
theorem source_trace_work_on_mismatch (F : V→V) (P : V→ℝ) (Y D : Generator 1)
    (q p : V) (U : Mat) (g : ℝ) (cy : Y.field q=0) (cd : D.field p=0)
    (ou : U.transpose*U=1) (du : U.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2))
    (data : unitSpherePlacement F Y D q) (trace : unitSphereTraceData F P q) :
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p
    roundAreaIntegral (fun b=>dot (divergence (pullMetric F) (X b)) (Z (X b)))=
      3*roundAreaIntegral (fun b=>let v:=fderiv ℝ F (X b) (Z (X b));dot v v) := by
  intro X Z
  have pt (b) :=data _ (unit_mark_zero_time q U ou b).1 (unit_mark_zero_time q U ou b).2
  have tr (b) :=trace _ (unit_mark_zero_time q U ou b).1 (unit_mark_zero_time q U ou b).2
  have work:=regular_sphere_pressure_work F P Y D q p U g cy cd ou du sg (fun b=>(pt b).1) (fun b=>(pt b).2.2)
    (fun b _=>⟨(pt b).2.1,(tr b).2.2,(tr b).2.1⟩)
  unfold roundAreaIntegral
  refine Eq.trans ?_ (work.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc;intro b _
    exact congrArg (fun v=>Real.sin b.1*v) (((pressure_reads_force (tr b).2.1).self_of_nhds.2 (Z (X b))).symm)
  · congr 1;apply setIntegral_congr_fun measurableSet_Icc;intro b _
    have df:=(pt b).1.differentiableAt (by decide)
    have eq:=(euler_mismatch_push F q p (X b) df (pt b).2.1).trans
      (physical_euler_mismatch F Y D q p U g b.1 b.2 cy cd ou du sg df (pt b).2.2.self_of_nhds)
    exact congrArg (fun v=>Real.sin b.1*dot v v) eq.symm

/-- At corresponding physical points the inverse mismatch is exactly
minus DF applied to the forward mismatch. The sign follows from the
derivative of the actual reciprocal map, including at polar marks. -/
theorem inverse_mismatch_at_image (F : V→V) (Y D : Generator 1) (q p x : V)
    (placement : puncturedVolumePlacement F Y D q p) (nx : x≠q) :
    let G:=puncturedPlacementInverse F q
    eulerMismatchField G p q (F x)= -fderiv ℝ F x (eulerMismatchField F q p x) := by
  intro G
  obtain ⟨left,_⟩:=punctured_inverse_values F q p placement.1
  obtain ⟨ny,back⟩:=left x nx
  change G (F x)=x at back
  obtain ⟨_,gc,vol⟩:=punctured_inverse_calculus F Y D q p placement
  have dg:=(gc _ ny).2.1.differentiableAt (by decide)
  have df:=(placement.2 x nx).1.differentiableAt (by decide)
  have eq : G ∘ F =ᶠ[𝓝 x] id:=(eventually_ne_nhds nx).mono fun z nz=>(left z nz).2
  have chain:=eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x dg df,fderiv_id] at chain
  have inj : Function.Injective (fderiv ℝ G (F x)):=by
    have unit : (jac G (F x)).det=1:=chartJac_eq dg ▸ vol _ ny
    rw [show (fderiv ℝ G (F x) : V→V)=(jac G (F x)).mulVec from (funext fun w=>mat_action G (F x) w).symm]
    exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (unit.symm ▸ isUnit_one))
  apply inj
  rw [euler_mismatch_push G p q _ dg (vol _ ny),back,map_neg,euler_mismatch_push F q p _ df (placement.2 x nx).2.1]
  have cancel : fderiv ℝ G (F x) (fderiv ℝ F x (x-q))=x-q:=DFunLike.congr_fun chain (x-q)
  have subeq : fderiv ℝ G (F x) (fderiv ℝ F x (x-q)-(F x-p))=(x-q)-fderiv ℝ G (F x) (F x-p):=by rw [map_sub,cancel]
  rw [subeq];abel

end
end Ericksen.Plane.Dilation
