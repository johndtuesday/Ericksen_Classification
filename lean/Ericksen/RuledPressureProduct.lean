import Ericksen.RuledPrincipalArea
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Logarithmic differentiation of a nonvanishing scalar reading along a coordinate axis. -/
theorem ruling_log_partial {F : V→ℝ} {y : V} (d : DifferentiableAt ℝ F y) (nz : F y≠0) (i : Fin 3) :
    pd i (Real.log ∘ F) y=(F y)⁻¹*pd i F y :=
  DFunLike.congr_fun ((Real.hasDerivAt_log nz).comp_hasFDerivAt y d.hasFDerivAt).fderiv _

/-- In the pressure-normalized clock gauge the actual projector pressure
cancels the logarithmic lapse rate. Multiplication by the positive area
therefore produces a quantity with zero clock derivative. -/
theorem ruled_pressure_product {Y n : V→V} {p H : V→ℝ} {y : V}
    (sy : ContDiffAt ℝ 2 Y y) (dn : DifferentiableAt ℝ n (Y y)) (dh : DifferentiableAt ℝ H y)
    (ch : normalChart Y (n ∘ Y) H y) (inj : Function.Injective (fderiv ℝ Y y)) (pos : 0<ruledGram Y y)
    (gauge : ∀ᶠ z in 𝓝 y,p (Y z)+Real.log (H z)=0)
    (bal : pressureBalances (Tilt.tensor n n) p (Y y)) :
    pd 0 (fun z=>H z*ruledLeafArea Y z) y=0 := by
  let A:=ruledLeafArea Y
  have hp:=ch.self_of_nhds.1
  have pa : 0<A y:=by rw [show A=Real.sqrt ∘ ruledGram Y from ruled_area_eq_sqrt Y];exact Real.sqrt_pos.mpr pos
  have ⟨da,ar⟩:=ruled_area_clock_trace sy (dn.comp y (sy.differentiableAt (by decide))) dh ch inj pos
  have pr:=(normal_pressure_readings sy dn dh ch inj bal).2
  have dp:=bal.self_of_nhds.1.comp y (sy.differentiableAt (by decide))
  have dl:=(Real.hasDerivAt_log hp.ne').comp_hasFDerivAt y dh.hasFDerivAt
  have jets:=dp.hasFDerivAt.add dl
  have gz:=pd_congr gauge 0
  have sum : pd 0 (fun z=>p (Y z)+Real.log (H z)) y=pd 0 (p ∘ Y) y+(H y)⁻¹*pd 0 H y:=DFunLike.congr_fun jets.fderiv _
  rw [sum,show pd 0 (fun _ : V=>(0:ℝ)) y=0 by simp [pd],pr,←ar, ruling_log_partial da pa.ne' 0] at gz
  · change pd 0 (fun z=>H z*A z) y=0
    have prod : pd 0 (fun z=>H z*A z) y=H y*pd 0 A y+A y*pd 0 H y:=DFunLike.congr_fun (dh.hasFDerivAt.mul da.hasFDerivAt).fderiv _
    rw [prod];field_simp [hp.ne',pa.ne'] at gz; linarith only [gz]

/-- Projection onto a coordinate section by setting one label to zero. -/
def rulingErase (i : Fin 3) : V→L[ℝ]V:=ContinuousLinearMap.id ℝ V-(ContinuousLinearMap.proj i).smulRight (basisVector i)

/-- Erasing a coordinate kills its axis and fixes each other axis. -/
theorem ruling_erase_axis (i j : Fin 3) : rulingErase i (basisVector j) = if i=j then 0 else basisVector j := by
  by_cases h : i=j
  · subst j; simp [rulingErase,basisVector]
  · simp [rulingErase,basisVector,h]

/-- A zero coordinate derivative on a germ gives equality with the
restriction to the coordinate section, uniformly in both other parameters. -/
theorem ruling_freeze_axis {F : V→ℝ} (i : Fin 3)
    (d : ∀ᶠ y in 𝓝 (0:V),DifferentiableAt ℝ F y ∧ pd i F y=0) :
    F =ᶠ[𝓝 (0:V)] F ∘ rulingErase i := by
  let G (t : ℝ) (y : V):=y+t • basisVector i
  have cg : Continuous (fun z : ℝ×V=>G z.1 z.2):=continuous_snd.add (continuous_fst.smul continuous_const)
  have lim : Tendsto (fun z : ℝ×V=>G z.1 z.2) (𝓝 (0,0)) (𝓝 0):=by simpa [G] using cg.tendsto ((0:ℝ),(0:V))
  have flat:=ruling_transport_constant (x:=(0:V)) (H:=fun t y=>F (G t y)) (by
    filter_upwards [lim.eventually d] with z h
    have line : HasDerivAt (fun t=>G t z.2) (basisVector i) z.1:=by simpa [G] using ((hasDerivAt_id z.1).smul_const (basisVector i)).const_add z.2
    simpa only [show fderiv ℝ F (G z.1 z.2) (basisVector i)=0 from h.2] using h.1.hasFDerivAt.comp_hasDerivAt z.1 line)
  have l : Tendsto (rulingErase i) (𝓝 0) (𝓝 0):=by simpa using (rulingErase i).continuous.tendsto (0:V)
  filter_upwards [((continuous_apply i).continuousAt.prodMk_nhds l).eventually flat] with y h
  simpa [G,rulingErase,Function.comp_def] using h

/-- The coordinate derivative of a reading restricted to a coordinate
section, in any retained direction. -/
theorem ruling_section_partial {F : V→ℝ} {y : V} {i j : Fin 3} (h : i≠j)
    (d : DifferentiableAt ℝ F (rulingErase i y)) :
    pd j (F ∘ rulingErase i) y=pd j F (rulingErase i y) := by
  unfold pd;rw [fderiv_comp y d (rulingErase i).differentiableAt,(rulingErase i).fderiv,ContinuousLinearMap.comp_apply,ruling_erase_axis,if_neg h]

end
end Ericksen.Repeated
