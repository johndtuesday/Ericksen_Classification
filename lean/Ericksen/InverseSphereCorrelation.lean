import Ericksen.PressureOrbitSegment
import Mathlib.MeasureTheory.Function.Jacobian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Round-area substitution for an injective differentiable change of
labels covering the angular rectangle up to null sets in both copies.
It accepts a signed local Jacobian law and derives the integral identity. -/
theorem round_inverse_substitution (u : ℝ×ℝ→ℝ) (M : ℝ×ℝ→ℝ×ℝ) (B : Set (ℝ×ℝ))
    (meas : MeasurableSet B) (dom : B⊆sphereWorkDomain) (maps : MapsTo M B sphereWorkDomain)
    (co : B =ᵐ[volume] sphereWorkDomain) (onto : M '' B =ᵐ[volume] sphereWorkDomain) (inj : InjOn M B)
    (dm : ∀ z∈B,DifferentiableAt ℝ M z)
    (area : ∀ z∈B,Real.sin (M z).1*(fderiv ℝ M z).det=Real.exp (-3*u z)*Real.sin z.1) (f h : ℝ×ℝ→ℝ)
    (read : ∀ z∈B,f (M z)=h z) :
    roundAreaIntegral f=roundAreaIntegral (fun z=>h z*Real.exp (-3*u z)) := by
  letI : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let s:=fun z : ℝ×ℝ=>Real.sin z.1
  have pos (z : ℝ×ℝ) (hz : z∈sphereWorkDomain) : 0≤s z:=Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1 hz.2.1
  unfold roundAreaIntegral
  rw [←setIntegral_congr_set (f:=fun z : ℝ×ℝ=>Real.sin z.1*f z) onto,
    integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ×ℝ)) meas (fun z hz=>(dm z hz).hasFDerivAt.hasFDerivWithinAt) inj,
    ←setIntegral_congr_set (f:=fun z : ℝ×ℝ=>Real.sin z.1*(h z*Real.exp (-3*u z))) co]
  apply setIntegral_congr_fun meas
  intro z hz
  have e:=congrArg abs (area z hz)
  rw [abs_mul,abs_of_nonneg (pos _ (maps hz)),abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pos z (dom hz)))] at e
  simp only [smul_eq_mul,read z hz]
  linear_combination h z*e

/-- Data for a single regular inverse quotient, on a possibly cut angular
rectangle. Only geometry and regularity enter. Each retained target mark
has a local Cartesian inverse and a co-rotating chart germ. A finite
regular source orbit reaches that mark from its unit representative. -/
def regularInverseQuotient (F G : V→V) (P : V→ℝ) (Y D : Generator 1)
    (q p : V) (U T : Mat) (g c k : ℝ) (M : ℝ×ℝ→ℝ×ℝ) (B : Set (ℝ×ℝ)) : Prop :=
  let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 h ∧ MeasurableSet B ∧ B⊆sphereWorkDomain ∧ MapsTo M B sphereWorkDomain ∧
  B =ᵐ[volume] sphereWorkDomain ∧ M '' B =ᵐ[volume] sphereWorkDomain ∧ InjOn M B ∧
  ∀ b∈B,let y:=regularShellMark p T b;let x:=G y
    DifferentiableAt ℝ M b ∧ F x=y ∧ DifferentiableAt ℝ G y ∧ (G ∘ F =ᶠ[𝓝 x] id) ∧
    (G ∘ spinShellChart p T c =ᶠ[𝓝 (![0,b.1,b.2] : V)] spinShellChart q U g ∘ angularLift u M) ∧
    ∃ γ : ℝ→V,γ 0=regularShellMark q U (M b) ∧ γ (u b)=x ∧
      ∀ t∈uIcc 0 (u b),let w:=γ t;HasDerivAt γ (Y.field w) t ∧ w≠q ∧
        ContDiffAt ℝ 2 F w ∧ DifferentiableAt ℝ P w ∧
        (∀ᶠ v in 𝓝 w,(chartJac F v).det=1 ∧ fderiv ℝ F v (Y.field v)=D.field (F v)) ∧ fderiv ℝ P w (Y.field w)=k

/-- At corresponding points of a differentiable local inverse, physical
unit determinant in the forward placement gives unit determinant for G. -/
theorem inverse_unit_volume (F G : V→V) (x : V) (df : DifferentiableAt ℝ F x) (dg : DifferentiableAt ℝ G (F x))
    (inv : G ∘ F =ᶠ[𝓝 x] id) (vol : (chartJac F x).det=1) : (jac G (F x)).det=1 := by
  have eq : jac (G ∘ F) x=1:=by
    ext i j
    change fderiv ℝ (G ∘ F) x (basisVector j) i=_
    rw [inv.fderiv_eq (𝕜:=ℝ),fderiv_id];simp [basisVector,one_apply,eq_comm]
  rw [jac_comp G F x dg df] at eq
  have h:=congrArg Matrix.det eq
  rw [chartJac_eq df] at vol
  simpa [det_mul,vol] using h

/-- Both weighted target correlations equal the source pressure pairing.
The area factor, pressure shift and positive inverse-radius sign are
derived from the supplied physical quotient data. -/
theorem inverse_pressure_correlation (F G : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat)
    (g c k : ℝ) (M : ℝ×ℝ→ℝ×ℝ) (B : Set (ℝ×ℝ))
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sc : D.spin=c • T.mulVec (basisVector 2))
    (chart : regularInverseQuotient F G P Y D q p U T g c k M B) :
    let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    let I:=roundAreaIntegral fun a=>P (regularShellMark q U a)*unitRadialComponent (eulerMismatchField F q p) q U a
    I=roundAreaIntegral (fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b)) ∧
    I=(1/3)*roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c h b) := by
  intro u h I
  obtain ⟨ru,rh,meas,sub,maps,co,onto,inj,point⟩:=chart
  have area (b) (hb : b∈B) : Real.sin (M b).1*(fderiv ℝ M b).det=Real.exp (-3*u b)*Real.sin b.1:=by
    obtain ⟨dm,hit,dg,inv,ag,γ,_,stop,seg⟩:=point b hb
    have en:=seg (u b) right_mem_uIcc
    rw [stop] at en
    have dg':=hit.symm ▸ dg
    have vol:=inverse_unit_volume F G _ (en.2.2.1.differentiableAt (by decide)) dg' inv en.2.2.2.2.1.self_of_nhds.1
    rw [hit] at vol
    exact inverse_quotient_area G p q T U c g u M b dt du (ru.differentiable le_rfl b) dm dg vol ag
  have read (b) (hb : b∈B) : P (regularShellMark q U (M b))=h b-k*u b ∧ unitRadialComponent (eulerMismatchField F q p) q U (M b)=azimuthDerivative c u b :=by
    obtain ⟨_,hit,dg,inv,_,γ,start,stop,seg⟩:=point b hb
    exact inverse_section_transport F G P Y D q p U T c k (M b) b cy cd ou ot dt sc hit (hit.symm ▸ dg) inv
      (ru.differentiable le_rfl b) γ start stop seg
  have transfer:=round_inverse_substitution u M B meas sub maps co onto inj (fun z hz=>(point z hz).1) area
    (fun a=>P (regularShellMark q U a)*unitRadialComponent (eulerMismatchField F q p) q U a)
    (fun b=>(h b-k*u b)*azimuthDerivative c u b)
    (fun b hb=>congrArg₂ (·*·) (read b hb).1 (read b hb).2)
  have su (s) : u (s,2*Real.pi)=u (s,0):=section_observable_period (centeredLogRadius q ∘ G) p T s
  have sh (s) : h (s,2*Real.pi)=h (s,0):=section_observable_period (P ∘ G) p T s
  have result:=transfer.trans (weighted_angular_pressure_parts c k u h ru rh su sh)
  exact ⟨result.trans (by simpa using (weighted_angular_pressure_parts c 0 u h ru rh su sh).symm),result⟩

/-- The manuscript's direct pressure correlations in I.4.2 for a complete
regular source sphere equipped with regular inverse quotient data. Applying
the theorem to a reversed placement uses the corresponding reversed data. -/
theorem regular_sphere_target_energy (F G : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat)
    (g c k : ℝ) (M : ℝ×ℝ→ℝ×ℝ) (B : Set (ℝ×ℝ))
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z) ∧ ContDiffAt ℝ 1 P (regularShellMark q U z))
    (law : ∀ z,∀ᶠ v in 𝓝 (regularShellMark q U z),(chartJac F v).det=1 ∧
      fderiv ℝ F v (Y.field v)=D.field (F v) ∧ fderiv ℝ P v (Y.field v)=k)
    (data : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x)
    (chart : regularInverseQuotient F G P Y D q p U T g c k M B) :
    let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    let m:=fun z : ℝ×ℝ=>angularMismatch D g (vectorShellProfile F q p U) z.1 z.2
    let E:=roundAreaIntegral fun z=>dot (m z) (m z)
    E=roundAreaIntegral (fun b=>h b*azimuthDerivative c u b*Real.exp (-3*u b)) ∧
    E=(1/3)*roundAreaIntegral (fun b=>Real.exp (-3*u b)*azimuthDerivative c h b) := by
  have a:=regular_sphere_source_energy F P Y D q p U g k cy cd ou du sg reg law data
  have b:=inverse_pressure_correlation F G P Y D q p U T g c k M B cy cd ou du ot dt sc chart
  exact ⟨a.trans b.1,a.trans b.2⟩

end
end Ericksen.Plane.Dilation
