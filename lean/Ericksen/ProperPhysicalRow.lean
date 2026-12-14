import Ericksen.ProperFlowCovariance

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Actual matching of the two section maps gives both transverse columns
of the Cartesian placement derivative. The third column is the physical
infinitesimal matching identity. -/
theorem proper_section_columns (s t : OrbitSection) (Y D : Generator 1) (F : V → V) (x : P)
    (sc : t.scale=s.scale) (nz : s.scale≠0) (ds : DifferentiableAt ℝ s.position x)
    (dt : DifferentiableAt ℝ t.position x) (df : DifferentiableAt ℝ F (physicalPoint s x))
    (section_eq : ∀ᶠ z in 𝓝 x,F (physicalPoint s z)=physicalPoint t z)
    (push : fderiv ℝ F (physicalPoint s x) (Y.field (physicalPoint s x))=D.field (F (physicalPoint s x))) :
    chartJac F (physicalPoint s x)*(properOrbitReading Y s x).axes x=(properOrbitReading D t x).axes x := by
  have ac:=df.hasFDerivAt.comp x ((ds.hasFDerivAt.const_smul s.scale).const_add s.origin)
  have bc:=(dt.hasFDerivAt.const_smul t.scale).const_add t.origin
  have e:=ac.unique (bc.congr_of_eventuallyEq section_eq)
  have tang (i : Fin 2) : fderiv ℝ F (physicalPoint s x) (s.tangent i x)=t.tangent i x:=by
    apply smul_right_injective V nz
    simpa only [OrbitSection.tangent,dir,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul,sc] using DFunLike.congr_fun e (basisVector i)
  have act (i : Fin 3) : (chartJac F (physicalPoint s x)).mulVec (((properOrbitReading Y s x).axes x).transpose i)=
      ((properOrbitReading D t x).axes x).transpose i :=by
    rw [chartJac_eq df,mat_action];fin_cases i
    · exact tang 0
    · exact tang 1
    · change fderiv ℝ F _ ((properOrbitReading Y s x).velocity x)=(properOrbitReading D t x).velocity x
      rw [proper_reading_velocity,proper_reading_velocity];exact push.trans (congrArg D.field section_eq.self_of_nhds)
  ext i j;exact congrFun (act j) i

/-- Testing the unsubtracted stress current against the three source columns
gives exactly the velocity pairings in the target. -/
theorem proper_section_pairings (s t : OrbitSection) (Y D : Generator 1) (F : V → V) (x : P)
    (cols : chartJac F (physicalPoint s x)*(properOrbitReading Y s x).axes x=(properOrbitReading D t x).axes x)
    (vel : (chartJac F (physicalPoint s x)).mulVec (Y.field (physicalPoint s x))=D.field (physicalPoint t x)) :
    ((properOrbitReading Y s x).axes x).transpose.mulVec (properStressCurrent F s Y (s.position x))=
      ((properOrbitReading D t x).axes x).transpose.mulVec ((properOrbitReading D t x).velocity x) := by
  change ((properOrbitReading Y s x).axes x).transpose.mulVec (((chartJac F (physicalPoint s x)).transpose*chartJac F (physicalPoint s x)).mulVec (Y.field (physicalPoint s x)))=_
  rw [←mulVec_mulVec,vel,mulVec_mulVec,←transpose_mul,cols,proper_reading_velocity];rfl

/-- The divergence of the full rescaled current has density ε(k+L) when the
physical force reads k and the material trace reads L at the section point. -/
theorem proper_stress_current_balance (s : OrbitSection) (Y : Generator 1) (F : V → V) (x : P)
    (reg : ContDiffAt ℝ 2 F (physicalPoint s x)) (k L : ℝ)
    (read : dot (divergence (pullMetric F) (physicalPoint s x)) (Y.field (physicalPoint s x))+(pullMetric F (physicalPoint s x)).trace=k+L) :
    DifferentiableAt ℝ (properStressCurrent F s Y) (s.position x) ∧
    vectorDiv (properStressCurrent F s Y) (s.position x)=s.scale*(k+L) := by
  let p:=physicalPoint s x
  let W:=fun z=>(pullMetric F z).mulVec (Y.field z)
  have dm:=pullMetric_diff F reg
  have dy:=(similarity_field_derivative Y p).differentiableAt
  have dw : DifferentiableAt ℝ W p:=by
    apply differentiableAt_pi.mpr;intro i
    change DifferentiableAt ℝ (fun z=>∑ j,pullMetric F z i j*Y.field z j) p
    exact DifferentiableAt.sum fun j _=>(dm i j).mul (differentiableAt_pi.mp dy j)
  refine ⟨dw.comp (s.position x) (((hasFDerivAt_id (s.position x)).const_smul s.scale).const_add s.origin).differentiableAt,?_⟩
  change vectorDiv (fun z=>W (s.origin+s.scale • z)) (s.position x)=_
  rw [proper_zoom_div _ _ _ _ dw]
  congr 1;exact (proper_stress_divergence _ Y p dm (Eventually.of_forall fun z i j=>by
    change (∑ k,chartJac F z k i*chartJac F z k j)=_;exact Finset.sum_congr rfl (fun k _=>mul_comm _ _))).trans read

/-- An actual matched physical placement on an open section gives the signed
planar pressure equation at each regular label. Chart basis, metric tests
and cubic transport are conclusions of the construction. -/
theorem proper_physical_row (s t : OrbitSection) (Y D : Generator 1) (F : V → V) (x : P)
    (k L : ℝ) (sc : t.scale=s.scale) (nz : s.scale≠0)
    (sr : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ 2 s.position z ∧ DifferentiableAt ℝ t.position z)
    (fr : ContDiffAt ℝ 2 F (physicalPoint s x))
    (law : ∀ᶠ z in 𝓝 (physicalPoint s x),DifferentiableAt ℝ F z ∧ fderiv ℝ F z (Y.field z)=D.field (F z))
    (onsec : ∀ᶠ z in 𝓝 x,F (physicalPoint s z)=physicalPoint t z)
    (floor : ∀ᶠ z in 𝓝 x,(properOrbitReading Y s z).speed z≠0 ∧ (properOrbitReading D t z).speed z≠0 ∧
      discr ((properOrbitReading Y s z).metric z)≠0)
    (read : dot (divergence (pullMetric F) (physicalPoint s x)) (Y.field (physicalPoint s x))+(pullMetric F (physicalPoint s x)).trace=k+L) :
    properPlanarRow s t Y D s.scale k L x := by
  obtain ⟨q,cy,_,_⟩:=Y.unique_center one_ne_zero
  obtain ⟨p,cd,_,_⟩:=D.unique_center one_ne_zero
  have reg:=sr.self_of_nhds.1
  have at0:=proper_flow_slice s Y q x nz
  have bal:=proper_stress_current_balance s Y F x fr k L read
  apply proper_planar_row_of_transport s t Y D _ k L (properSectionFlow s Y q) (properStressCurrent F s Y) x
  · exact proper_flow_regular _ _ _ _ 2 (by simpa only [labels_slice] using reg)
  · simpa only [at0] using bal.1
  · simpa only [at0] using bal.2
  · exact sr.mono fun z h=>proper_flow_basis s Y q z cy nz (h.1.of_le (by decide))
  · have ct : ContinuousAt (physicalPoint s) x:=continuousAt_const.add (continuousAt_const.smul reg.continuousAt)
    filter_upwards [sr,ct.tendsto.eventually law,eventually_eventually_nhds.mpr onsec,floor] with z rz hz ez den
    refine ⟨den.1,den.2.1,den.2.2,?_⟩
    rw [proper_flow_slice _ _ _ _ nz]
    apply proper_section_pairings
    · exact proper_section_columns _ _ _ _ _ _ sc nz (rz.1.differentiableAt (by decide)) rz.2 hz.1 ez hz.2
    · rw [chartJac_eq hz.1,mat_action,hz.2,ez.self_of_nhds]
  · exact (proper_section_piola s Y D q p cy cd F x nz (reg.of_le (by decide)) law).mono fun h e=>congrFun e 2

end
end Ericksen.Plane.Dilation
