import Ericksen.PuncturedPhysicalInverse

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- For two reciprocal matched physical developments the angular domain
obtained by cutting both rulers is open and conull. Its image covers the
other rectangle up to measure zero, and the measured label map is injective there. -/
theorem physical_angular_coverage (F G : V→V) (Y D : Generator 1) (q p : V) (U T : Mat) (g c : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (rf : puncturedMatched F Y D q p) (rg : puncturedMatched G D Y p q)
    (left : ∀ x,x≠q → G (F x)=x) (right : ∀ y,y≠p → F (G y)=y) :
    let M:=measuredOrbitMap G p q T U g;let B:=pairedAngularDomain M
    IsOpen B ∧ B⊆sphereWorkDomain ∧ MapsTo M B sphereWorkDomain ∧
    B =ᵐ[volume] sphereWorkDomain ∧ M '' B =ᵐ[volume] sphereWorkDomain ∧ InjOn M B := by
  intro M B
  let N:=measuredOrbitMap F q p U T c
  have fp (z) :=rf _ (unit_mark_noncentral q U ou z)
  have gp (z) :=rg _ (unit_mark_noncentral p T ot z)
  have back : LeftInvOn N M openAngularRectangle:=fun b hb=>(physical_orbit_return F G Y D q p U T g c cy cd ou du ot dt sg sc rf b hb (gp b).1 (right _ (unit_mark_noncentral p T ot b))).1
  have forth : LeftInvOn M N openAngularRectangle:=fun a ha=>(physical_orbit_return G F D Y p q T U c g cd cy ot dt ou du sc sg rg a ha (fp a).1 (left _ (unit_mark_noncentral q U ou a))).1
  have dm (b) (hb : M b∈openAngularRectangle) :=(measured_label_regular G p q T U g b ou du (gp b).1 (gp b).2.1 hb).1
  have dn (a) (ha : N a∈openAngularRectangle) :=(measured_label_regular F q p U T c a ot dt (fp a).1 (fp a).2.1 ha).1
  have mrange (b) :=(measured_section_value G p q T U g b ou (gp b).1).1
  have nrange (a) :=(measured_section_value F q p U T c a ot (fp a).1).1
  have bij:=paired_angular_bijection M N back forth
  refine ⟨paired_angular_open M (fun z hz=>(dm z hz).continuousAt),fun _ h=>angular_rectangle_open.2 h.1,
    fun z _=>mrange z,reciprocal_cut_conull M N (fun {z} _=>mrange z) back (fun z hz=>(dn z hz).differentiableAt (by decide)),?_,bij.1.injOn⟩
  change M '' pairedAngularDomain M =ᵐ[volume] _
  rw [bij.2]
  exact reciprocal_cut_conull N M (fun {z} _=>nrange z) forth (fun z hz=>(dm z hz).differentiableAt (by decide))

/-- A globally defined C¹ pressure on the punctured source has constant
work k along the matched generator. Regularity and the slope are explicit inputs. -/
def puncturedPressureSlope (P : V→ℝ) (Y : Generator 1) (q : V) (k : ℝ) : Prop :=
  ∀ x,x≠q → ContDiffAt ℝ 1 P x ∧ fderiv ℝ P x (Y.field x)=k

/-- All regular inverse quotient data of the pressure theorem are constructed
from a single punctured-space bijective, unit-determinant placement with
matched proper similarities and a supplied constant-slope pressure. -/
theorem physical_regular_inverse_quotient (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat) (g c k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (placement : puncturedVolumePlacement F Y D q p) (pressure : puncturedPressureSlope P Y q k) :
    let G:=puncturedPlacementInverse F q;let M:=measuredOrbitMap G p q T U g
    regularInverseQuotient F G P Y D q p U T g c k M (pairedAngularDomain M) := by
  intro G M
  obtain ⟨rf,rg,_⟩:=punctured_inverse_calculus F Y D q p placement
  obtain ⟨left,right⟩:=punctured_inverse_values F q p placement.1
  obtain ⟨op,sub,maps,co,onto,inj⟩:=physical_angular_coverage F G Y D q p U T g c cy cd ou du ot dt sg sc rf rg
    (fun x nx=>(left x nx).2) (fun y ny=>(right y ny).2)
  have prof:=punctured_inverse_profiles G P q p T ot (fun y ny=>⟨(rg y ny).1,(rg y ny).2.1⟩) (fun x nx=>(pressure x nx).1)
  refine ⟨prof.1,prof.2,op.measurableSet,sub,maps,co,onto,inj,?_⟩
  intro b hb
  let y:=regularShellMark p T b;let x:=G y;let u:=inverseRadiusProfile G q p T b;let a:=M b
  have ny:=unit_mark_noncentral p T ot b
  have pair:=right _ ny
  have inv : G ∘ F =ᶠ[𝓝 x] id:=(eventually_ne_nhds pair.1).mono fun w hw=>(left w hw).2
  have lift:=measured_quotient_lift G Y D q p U T g c b cy cd ou du ot dt sg sc rg hb.2
  let γ:=fun t : ℝ=>spinShellChart q U g ![t,a.1,a.2]
  refine ⟨lift.1.differentiableAt (by decide),pair.2,(rg _ ny).2.1.differentiableAt (by decide),inv,lift.2,
    γ,spin_shell_zero q U g a,(measured_section_value G p q T U g b ou pair.1).2,?_⟩
  intro t _
  have nz : γ t≠q:=spin_chart_noncentral q U g ou _
  refine ⟨spin_shell_time Y q U g t a cy ou du sg,nz,(rf _ nz).2.1,(pressure _ nz).1.differentiableAt le_rfl,?_,(pressure _ nz).2⟩
  filter_upwards [eventually_ne_nhds nz] with v hv
  exact ⟨(placement.2 v hv).2.1,(rf v hv).2.2⟩

end
end Ericksen.Plane.Dilation
