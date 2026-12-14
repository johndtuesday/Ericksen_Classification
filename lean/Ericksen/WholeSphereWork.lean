import Ericksen.SphereWorkDivergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- One angular copy of the round unit sphere. The spherical area density
in these coordinates is sin(colatitude). -/
def sphereWorkDomain : Set (ℝ×ℝ) := Icc (0,0) (Real.pi,2*Real.pi)

/-- The complete closed angular rectangle is the closure of its positive-area
interior. This also covers the coordinate seam and both degenerate polar edges. -/
theorem sphere_work_domain_closure :
    closure ((Ioo 0 Real.pi) ×ˢ (Ioo 0 (2*Real.pi)))=sphereWorkDomain := by
  rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne,closure_Ioo (show (0:ℝ)≠2*Real.pi by positivity),Icc_prod_Icc];rfl

/-- Continuity of the angular mismatch follows from C² regularity of the
Cartesian development on the physical unit sphere. -/
theorem regular_mismatch_continuous (F : V→V) (D : Generator 1) (q p : V) (U : Mat) (ω : ℝ)
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z)) :
    Continuous (fun z : ℝ×ℝ=>angularMismatch D ω (vectorShellProfile F q p U) z.1 z.2) := by
  let h:=Function.uncurry (vectorShellProfile F q p U)
  have rr (z) : ContDiffAt ℝ 2 h z:=vector_profile_regular F q p U z (reg z)
  have eq : (fun z : ℝ×ℝ=>angularMismatch D ω (vectorShellProfile F q p U) z.1 z.2)=
      fun z=>D.rotation (h z)-ω • angularRow h (0,1) z:=by
    funext z;exact congrArg (fun v=>D.rotation (h z)-ω • v) (sphere_coordinate_rows h z.1 z.2 (rr z)).2.1
  rw [eq];exact continuous_iff_continuousAt.mpr fun z=>(D.rotation.continuous.continuousAt.comp (rr z).continuousAt).sub
    ((angular_row_jet h z (0,1) (rr z)).continuousAt.const_smul ω)

/-- The genuine componentwise Cartesian Laplacian of a vector placement. -/
def placedLaplacian (F : V→V) (x : V) : V := fun i=>shearLaplacian (fun y=>F y i) x

/-- The physical Laplacian is continuous at every Cartesian C² mark. -/
theorem placed_laplacian_continuous (F : V→V) (x : V) (reg : ContDiffAt ℝ 2 F x) :
    ContinuousAt (placedLaplacian F) x := by
  apply continuousAt_pi.mpr;intro i
  change ContinuousAt (fun y=>∑ j,partialD j (partialD j (fun y=>F y i)) y) x
  apply ContDiffAt.continuousAt (𝕜:=ℝ) (n:=0);apply ContDiffAt.sum;intro j _
  have d:=((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector j))
  exact (d.fderiv_right (m:=0) (by decide)).clm_apply (contDiffAt_const (c:=basisVector j))

/-- Integrating a C¹ current over the full angular rectangle gives zero
total divergence if its polar flux vanishes and the longitude edges agree.
Only the interior differential identity is assumed. -/
theorem sphere_rectangle_cancellation (J : ℝ×ℝ→ℝ×ℝ) (W : ℝ×ℝ→ℝ)
    (reg : ContDiff ℝ 1 J) (ct : Continuous W)
    (eq : ∀ z : ℝ×ℝ,z.1∈Ioo 0 Real.pi → z.2∈Ioo 0 (2*Real.pi) →
      fderiv ℝ (fun u=>(J u).1) z (1,0)+fderiv ℝ (fun u=>(J u).2) z (0,1)=W z)
    (period : ∀ s,(J (s,2*Real.pi)).2=(J (s,0)).2)
    (ends : ∀ t,(J (0,t)).1=0 ∧ (J (Real.pi,t)).1=0) :
    ∫ z in sphereWorkDomain,W z=0 := by
  let f:=fun z=>(J z).1;let g:=fun z=>(J z).2
  let d:=fun z=>fderiv ℝ f z (1,0)+fderiv ℝ g z (0,1)
  have cf : ContDiff ℝ 1 f:=contDiff_fst.comp reg
  have cg : ContDiff ℝ 1 g:=contDiff_snd.comp reg
  have cd : Continuous d:=(((cf.continuous_fderiv le_rfl).clm_apply continuous_const).add ((cg.continuous_fderiv le_rfl).clm_apply continuous_const))
  have pp:=Real.pi_pos
  have all : EqOn d W sphereWorkDomain:=by
    rw [←sphere_work_domain_closure];exact closure_minimal (fun z hz=>eq z hz.1 hz.2) (isClosed_eq cd ct)
  let a : ℝ×ℝ:=(0,0);let b : ℝ×ℝ:=(Real.pi,2*Real.pi)
  have le : a≤b:=⟨pp.le,by dsimp [a,b];positivity⟩
  have green:=integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le f g _ _ a b le ∅ countable_empty cf.continuous.continuousOn cg.continuous.continuousOn
    (fun z _=>(cf.differentiable le_rfl z).hasFDerivAt) (fun z _=>(cg.differentiable le_rfl z).hasFDerivAt)
    (cd.continuousOn.integrableOn_compact isCompact_Icc)
  rw [←setIntegral_congr_fun (s:=sphereWorkDomain) measurableSet_Icc all]
  change (∫ z in Icc a b,d z)=0
  rw [show (∫ z in Icc a b,d z)=_ from green]
  simp only [a,b,f,g,period,sub_self,fun t=>(ends t).1,fun t=>(ends t).2,intervalIntegral.integral_zero,add_zero]

/-- The vector-energy identity on the entire single-valued regular physical
unit sphere. The two integrals use the full round area density and the
mismatch is obtained from the physical Euler fields. -/
theorem regular_sphere_vector_energy (F : V→V) (Y D : Generator 1) (q p : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z))
    (law : ∀ z : ℝ×ℝ,z.1∈Ioo 0 Real.pi → ∀ᶠ y in 𝓝 (regularShellMark q U z),fderiv ℝ F y (Y.field y)=D.field (F y)) :
    let X:=regularShellMark q U;let H:=vectorShellProfile F q p U
    let m:=fun z : ℝ×ℝ=>angularMismatch D ω H z.1 z.2
    (∫ z in sphereWorkDomain,Real.sin z.1*dot (placedLaplacian F (X z)) (m z))=
      3*∫ z in sphereWorkDomain,Real.sin z.1*dot (m z) (m z) := by
  intro X H m
  let h:=Function.uncurry H;let E:=physicalShellRow F q U 2;let J:=sphereWorkFlux D ω h E
  have rr (z) : ContDiffAt ℝ 2 h z:=vector_profile_regular F q p U z (reg z)
  have er (z) : ContDiffAt ℝ 1 E z:=physical_shell_row_regular F q U 2 z (reg z)
  have jj : ContDiff ℝ 1 J:=contDiff_iff_contDiffAt.mpr fun z=>sphere_work_flux_regular D ω h E z (rr z) (er z)
  have mc : Continuous m:=regular_mismatch_continuous F D q p U ω reg
  have lc : Continuous (fun z=>placedLaplacian F (X z)):=continuous_iff_continuousAt.mpr fun z=>
    (placed_laplacian_continuous F _ (reg z)).comp (regular_shell_mark_smooth q U).continuous.continuousAt
  have dp {v w : ℝ×ℝ→V} (cv : Continuous v) (cw : Continuous w) : Continuous (fun z=>dot (v z) (w z)):=
    continuous_finset_sum _ fun i _=>((continuous_apply i |>.comp cv).mul (continuous_apply i |>.comp cw))
  let work:=fun z : ℝ×ℝ=>Real.sin z.1*dot (placedLaplacian F (X z)) (m z)
  let energy:=fun z : ℝ×ℝ=>Real.sin z.1*dot (m z) (m z)
  have cw : Continuous work:=(Real.continuous_sin.comp continuous_fst).mul (dp lc mc)
  have ce : Continuous energy:=(Real.continuous_sin.comp continuous_fst).mul (dp mc mc)
  have eq (z : ℝ×ℝ) (hz : z.1∈Ioo 0 Real.pi) (_ : z.2∈Ioo 0 (2*Real.pi)) : fderiv ℝ (fun u=>(J u).1) z (1,0)+
      fderiv ℝ (fun u=>(J u).2) z (0,1)=work z-3*energy z:=by
    have ns:=(Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    have unit (y) := (physical_shell_angular_rows F q p U y ((reg y).differentiableAt (by decide))).2
    have cur:=sphere_work_current_divergence D ω h E z (rr z) (er z) ns (Eventually.of_forall unit)
    have lap:=regular_sphere_vector_laplacian F Y D q p U ω z.1 z.2 cy cd ort det spin ns (reg z) (law z hz)
    have v:=funext lap
    change placedLaplacian F (X z)=_ at v
    rw [cur];change Real.sin z.1*(dot _ (m z)-3*dot (m z) (m z))=_
    change Real.sin z.1*(dot (roundAngularLaplacian H z.1 z.2+2 • H z.1 z.2+angularMismatch D ω (angularMismatch D ω H) z.1 z.2+3 • m z) (m z)-3*dot (m z) (m z))=_
    rw [←v];dsimp only [energy,work];ring
  obtain ⟨period,ends⟩:=sphere_work_boundary F D q p U ω (fun z=>(reg z).differentiableAt (by decide))
  have total:=sphere_rectangle_cancellation J _ jj (cw.sub (continuous_const.mul ce)) eq (fun s=>by simpa using period s 0) ends
  have iw : IntegrableOn work sphereWorkDomain:=cw.continuousOn.integrableOn_compact isCompact_Icc
  have ie : IntegrableOn energy sphereWorkDomain:=ce.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub iw (ie.const_mul 3),integral_const_mul] at total
  exact sub_eq_zero.mp total

end
end Ericksen.Plane.Dilation
