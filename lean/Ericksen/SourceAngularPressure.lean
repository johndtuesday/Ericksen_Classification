import Ericksen.QuotientSphereMean

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The physical radial component of a Cartesian field on the unit source
section. For Z this is its actual log-radius component z₀. -/
def unitRadialComponent (A : V→V) (q : V) (U : Mat) (z : ℝ×ℝ) :=
  let x:=regularShellMark q U z;dot (x-q) (A x)

/-- A divergence-free vector field commuting with the homothety has zero
mean radial component on a regular unit section. -/
theorem equivariant_radial_mean_zero (A : V→V) (Y : Generator 1) (q : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (ort : U.transpose*U=1) (det : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 1 A (regularShellMark q U z))
    (div : ∀ z,vectorDiv A (regularShellMark q U z)=0)
    (law : ∀ z,let x:=regularShellMark q U z; fderiv ℝ A x (Y.field x)=A x+Y.rotation (A x)) :
    roundAreaIntegral (unitRadialComponent A q U)=0 := by
  have mean:=regular_quotient_flux_mean A Y q U ω cy ort det spin reg (fun _=>0) continuous_const (fun z=>by simpa using law z)
  have e : roundAreaIntegral (fun _=>0)=0:=by simp [roundAreaIntegral]
  change roundAreaIntegral _=3*roundAreaIntegral (unitRadialComponent A q U)+roundAreaIntegral _ at mean
  simp only [div,show ∀ v : V,dot v 0=0 from fun _=>dotProduct_zero _,e,add_zero] at mean
  linarith

/-- On the regular source sphere the pressure product PZ has transport
defect kZ. The mean of the defect vanishes for every constant pressure slope k. -/
theorem equivariant_pressure_reduction (Z : V→V) (P : V→ℝ) (Y : Generator 1) (q : V) (U : Mat) (ω k : ℝ)
    (cy : Y.field q=0) (ort : U.transpose*U=1) (det : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (rz : ∀ z,ContDiffAt ℝ 1 Z (regularShellMark q U z)) (rp : ∀ z,ContDiffAt ℝ 1 P (regularShellMark q U z))
    (div : ∀ z,vectorDiv Z (regularShellMark q U z)=0)
    (law : ∀ z,let x:=regularShellMark q U z; fderiv ℝ Z x (Y.field x)=Z x+Y.rotation (Z x))
    (slope : ∀ z,let x:=regularShellMark q U z;fderiv ℝ P x (Y.field x)=k) :
    let X:=regularShellMark q U
    roundAreaIntegral (fun z=>fderiv ℝ P (X z) (Z (X z)))=
      3*roundAreaIntegral (fun z=>P (X z)*unitRadialComponent Z q U z) := by
  intro X
  let A:=fun x=>P x • Z x
  have cz : Continuous (fun z=>Z (X z)):=continuous_iff_continuousAt.mpr fun z=>(rz z).continuousAt.comp (regular_shell_mark_smooth q U).continuous.continuousAt
  have cg : Continuous (unitRadialComponent Z q U):=radial_pairing_continuous q U _ cz
  have ra (z) : ContDiffAt ℝ 1 A (X z):=(rp z).smul (rz z)
  have ld (z) : fderiv ℝ A (X z) (Y.field (X z))=A (X z)+Y.rotation (A (X z))+k • Z (X z):=by
    have dj:=((rp z).differentiableAt le_rfl).hasFDerivAt.smul ((rz z).differentiableAt le_rfl).hasFDerivAt
    rw [show fderiv ℝ A (X z)=_ from dj.fderiv]
    change P (X z) • (fderiv ℝ Z (X z) (Y.field (X z))) + fderiv ℝ P (X z) (Y.field (X z)) • Z (X z)=_
    rw [law z,slope z,smul_add];simp only [A,map_smul];rfl
  have de (z) : vectorDiv A (X z)=fderiv ℝ P (X z) (Z (X z)):=by
    rw [Tilt.vdiv_smul ((rp z).differentiableAt le_rfl) ((rz z).differentiableAt le_rfl),div z,mul_zero,zero_add];rfl
  have dot_s (v w : V) (c : ℝ) : dot v (c • w)=c*dot v w:=by change dotProduct v (c • w)=_;rw [dotProduct_smul];rfl
  have target (z) : dot (X z-q) (A (X z))=P (X z)*unitRadialComponent Z q U z:=dot_s .. 
  have defect (z) : dot (X z-q) (k • Z (X z))=k*unitRadialComponent Z q U z:=dot_s ..
  have mean:=regular_quotient_flux_mean A Y q U ω cy ort det spin ra _ (cz.const_smul k) ld
  change roundAreaIntegral (fun z=>vectorDiv A (X z))=3*roundAreaIntegral (fun z=>dot (X z-q) (A (X z)))+
    roundAreaIntegral (fun z=>dot (X z-q) (k • Z (X z))) at mean
  simp only [de,target,defect,(round_area_linear _ _ k cg cg).2,equivariant_radial_mean_zero Z Y q U ω cy ort det spin rz div law,mul_zero,add_zero] at mean
  exact mean

/-- The actual Euler mismatch field on a single-valued regular unit sphere
satisfies the source pressure reduction of I.4.2, with the archived local
unit determinant, matching germ and constant-slope pressure hypotheses. -/
theorem regular_sphere_pressure_reduction (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U : Mat) (ω k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z) ∧ ContDiffAt ℝ 1 P (regularShellMark q U z))
    (law : ∀ z,∀ᶠ y in 𝓝 (regularShellMark q U z),(chartJac F y).det=1 ∧
      fderiv ℝ F y (Y.field y)=D.field (F y) ∧ fderiv ℝ P y (Y.field y)=k) :
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p
    (∫ z in sphereWorkDomain,Real.sin z.1*fderiv ℝ P (X z) (Z (X z)))=
      3*∫ z in sphereWorkDomain,Real.sin z.1*P (X z)*dot (X z-q) (Z (X z)) := by
  intro X Z
  have h:=equivariant_pressure_reduction Z P Y q U ω k cy ort det spin
    (fun z=>euler_mismatch_regular _ _ _ _ (reg z).1) (fun z=>(reg z).2)
    (fun z=>euler_mismatch_divergence _ _ _ _ (reg z).1 (law z).self_of_nhds.1)
    (fun z=>euler_mismatch_transport F Y D q p _ cy cd (reg z).1 ((law z).mono (fun _ a=>a.1)) ((law z).mono (fun _ a=>a.2.1)))
    (fun z=>(law z).self_of_nhds.2.2)
  simpa only [roundAreaIntegral,unitRadialComponent,mul_assoc] using h

/-- The integrated squared angular mismatch equals the correlation of the
source pressure profile with the physical radial component of Z. -/
theorem regular_sphere_source_energy (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U : Mat) (ω k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z) ∧ ContDiffAt ℝ 1 P (regularShellMark q U z))
    (law : ∀ z,∀ᶠ y in 𝓝 (regularShellMark q U z),(chartJac F y).det=1 ∧
      fderiv ℝ F y (Y.field y)=D.field (F y) ∧ fderiv ℝ P y (Y.field y)=k)
    (data : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x) :
    let X:=regularShellMark q U;let m:=fun z : ℝ×ℝ=>angularMismatch D ω (vectorShellProfile F q p U) z.1 z.2
    roundAreaIntegral (fun z=>dot (m z) (m z))=roundAreaIntegral (fun z=>P (X z)*unitRadialComponent (eulerMismatchField F q p) q U z) := by
  intro X m
  have w:=regular_sphere_pressure_work F P Y D q p U ω cy cd ort det spin (fun z=>(reg z).1) (fun z=>(law z).mono (fun _ a=>a.2.1))
    (fun z hz=>⟨(law z).self_of_nhds.1,data z hz⟩)
  have r:=regular_sphere_pressure_reduction F P Y D q p U ω k cy cd ort det spin reg law
  change _=3*roundAreaIntegral (fun z=>dot (m z) (m z)) at w
  simp only [roundAreaIntegral,unitRadialComponent,mul_assoc] at r w ⊢
  linarith only [w,r]

end
end Ericksen.Plane.Dilation
