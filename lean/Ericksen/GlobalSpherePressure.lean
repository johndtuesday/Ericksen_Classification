import Ericksen.FinitePhysicalSheets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- To recover a punctured-space bijective placement, it suffices to
exhibit one noncentral target point with exactly one noncentral preimage.
Surjectivity and constancy of the finite sheet count are derived. -/
theorem volume_placement_of_one_fiber (F : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) (one : ∃ y,y≠p ∧ ∃! x,x≠q ∧ F x=y) :
    puncturedVolumePlacement F Y D q p := by
  obtain ⟨y,ny,x,hx,uniq⟩:=one
  have rf:=local_placement_misses_center F Y D q p cy cd data
  let f:=puncturedSpaceMap F q p fun w nw=>(rf w nw).1
  let b : {v : V // v≠p}:=⟨y,ny⟩
  let a : f ⁻¹' {b}:=⟨⟨x,hx.1⟩,Subtype.ext hx.2⟩
  have oneHit : Nat.card (f ⁻¹' {b})=1:=Nat.card_eq_one_iff_exists.mpr ⟨a,fun v=>by
    apply Subtype.ext;apply Subtype.ext
    exact uniq v.val.val ⟨v.val.property,congrArg Subtype.val (show f v.val=b from v.property)⟩⟩
  have count:=physical_sheet_count F Y D q p U T g c cy cd ou du ot dt sg sc data
  exact ⟨⟨fun {v} hv=>(rf v hv).1,count.2.2 ⟨b,oneHit⟩,punctured_development_onto F Y D q p U T g c cy cd ou du ot dt sg sc data⟩,data⟩

/-- The source sphere has the required germ of determinant, matching,
and constant pressure slope at every unit mark, directly from the
punctured Cartesian placement and pressure data. -/
theorem punctured_source_pressure_inputs (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q : V) (U : Mat) (k : ℝ)
    (ou : U.transpose*U=1) (data : puncturedLocalPlacement F Y D q) (pressure : puncturedPressureSlope P Y q k) :
    let X:=regularShellMark q U
    (∀ z,ContDiffAt ℝ 2 F (X z) ∧ ContDiffAt ℝ 1 P (X z)) ∧
    ∀ z,∀ᶠ x in 𝓝 (X z),(chartJac F x).det=1 ∧ fderiv ℝ F x (Y.field x)=D.field (F x) ∧ fderiv ℝ P x (Y.field x)=k := by
  intro X
  have avoid (b) :=unit_mark_noncentral q U ou b
  exact ⟨fun b=>⟨(data _ (avoid b)).1,(pressure _ (avoid b)).1⟩,fun b=>(eventually_ne_nhds (avoid b)).mono
    fun z hz=>⟨(data _ hz).2.1,(data _ hz).2.2,(pressure _ hz).2⟩⟩

/-- The two regular-sphere correlations for a single forward punctured
bijective placement. The inverse, angular map, conull set, local chart
agreements and finite physical segments are all constructed in the proof. -/
theorem punctured_sphere_pressure_energy (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat) (g c k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (placement : puncturedVolumePlacement F Y D q p) (pressure : puncturedPressureSlope P Y q k)
    (stress : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x) :
    let G:=puncturedPlacementInverse F q;let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    let m:=fun z : ℝ×ℝ=>angularMismatch D g (vectorShellProfile F q p U) z.1 z.2
    let E:=roundAreaIntegral fun z=>dot (m z) (m z)
    E=roundAreaIntegral (fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b)) ∧
    E=(1/3)*roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c h b) := by
  obtain ⟨reg,law⟩:=punctured_source_pressure_inputs F P Y D q U k ou placement.2 pressure
  exact regular_sphere_target_energy F _ P Y D q p U T g c k _ _ cy cd ou du ot dt sg sc reg law stress
    (physical_regular_inverse_quotient F P Y D q p U T g c k cy cd ou du ot dt sg sc placement pressure)

/-- Euler matching on the entire unit source section propagates to every
noncentral point of a full punctured matched development by the physical
spin ray, with no restriction at either polar direction. -/
theorem punctured_radial_match (F : V→V) (Y D : Generator 1) (q p : V) (U : Mat) (g : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q)
    (shell : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z;fderiv ℝ F x (x-q)=F x-p) :
    ∀ x,x≠q → fderiv ℝ F x (x-q)=F x-p := by
  intro x nx
  let Z:=eulerMismatchField F q p
  obtain ⟨b,hb,endpt⟩:=spin_chart_closed_cover q x U g ou nx
  let γ:=fun t : ℝ=>spinShellChart q U g ![t,b.1,b.2]
  have pt (t) :=data _ (spin_chart_noncentral q U g ou ![t,b.1,b.2])
  have start : Z (γ 0)=0:=by
    have h:=data _ (unit_mark_noncentral q U ou b)
    change Z (spinShellChart q U g ![0,b.1,b.2])=0
    rw [spin_shell_zero];exact (mismatch_zero_iff_radial_match F q p _ (h.1.differentiableAt (by decide)) h.2.1).2 (shell b hb)
  have result:=commuting_zero_segment Z Y γ (centeredLogRadius q x) start (by
    intro t _
    have nz:=spin_chart_noncentral q U g ou ![t,b.1,b.2]
    have all:=eventually_ne_nhds nz
    exact ⟨spin_shell_time Y q U g t b cy ou du sg,(euler_mismatch_regular F q p _ (pt t).1).differentiableAt le_rfl,
      euler_mismatch_transport F Y D q p _ cy cd (pt t).1 (all.mono fun v h=>(data v h).2.1) (all.mono fun v h=>(data v h).2.2)⟩)
  change Z (spinShellChart q U g ![centeredLogRadius q x,b.1,b.2])=0 at result
  rw [endpt] at result
  exact (mismatch_zero_iff_radial_match F q p x ((data x nx).1.differentiableAt (by decide)) (data x nx).2.1).1 result

/-- With a punctured bijective physical placement, a nonpositive value
of either target expression for this trace pressure forces matching of
the pure dilation fields throughout the punctured Cartesian source. -/
theorem punctured_nonpositive_pure_dilation (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat) (g c k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (placement : puncturedVolumePlacement F Y D q p) (pressure : puncturedPressureSlope P Y q k)
    (stress : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x) :
    let G:=puncturedPlacementInverse F q;let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    (roundAreaIntegral (fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b))≤0 ∨
     roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c h b)≤0) →
    ∀ x,x≠q → fderiv ℝ F x (x-q)=F x-p := by
  intro G u h sign
  obtain ⟨reg,law⟩:=punctured_source_pressure_inputs F P Y D q U k ou placement.2 pressure
  have chart:=physical_regular_inverse_quotient F P Y D q p U T g c k cy cd ou du ot dt sg sc placement pressure
  have shell:=(nonpositive_correlation_dilation_germ F G P Y D q p U T g c k _ _ cy cd ou du ot dt sg sc reg law stress chart sign).1
  exact punctured_radial_match F Y D q p U g cy cd ou du sg placement.2 shell

end
end Ericksen.Plane.Dilation
