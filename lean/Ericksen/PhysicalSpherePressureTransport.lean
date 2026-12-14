import Ericksen.WeightedWorkRigidity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow MeasureTheory

/-- A single constant generator slope gives the finite pressure increment on every punctured ray. -/
theorem finite_ray_pressure (P : V→ℝ) (D : Generator 1) (p y : V) (k t : ℝ)
    (cd : D.field p=0) (slope : puncturedPressureSlope P D p k) (ny : y≠p) :
    P (properRay D p y t)=P y+k*t := by
  let f:=fun s=>P (properRay D p y s)-k*s
  have der (s : ℝ) : HasDerivAt f 0 s:=by
    have pt:=slope _ (orbit_centered_time D p y s ny).1
    have dh:=(pt.1.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s (proper_ray_time D p y cd s).2
    rw [pt.2] at dh
    simpa only [mul_one,sub_self] using dh.sub ((hasDerivAt_id s).const_mul k)
  have eq:=is_const_of_deriv_eq_zero (fun s=>(der s).differentiableAt) (fun s=>(der s).deriv) t 0
  simp only [f,(proper_ray_time D p y cd 0).1,mul_zero,sub_zero] at eq;linarith

/-- The differential of a pressure with constant generator slope is invariant
when paired with any tangent vector carried by the finite similarity. -/
theorem finite_ray_pressure_covector (P : V→ℝ) (D : Generator 1) (p y v : V) (k t : ℝ)
    (cd : D.field p=0) (slope : puncturedPressureSlope P D p k) (ny : y≠p) :
    fderiv ℝ P (properRay D p y t) (Real.exp t • linearPart (sphereRotation 0 D.spin) t v)=fderiv ℝ P y v := by
  have eq : (fun z=>P (properRay D p z t)) =ᶠ[𝓝 y] fun z=>P z+k*t:=
    (eventually_ne_nhds ny).mono fun z nz=>finite_ray_pressure P D p z k t cd slope nz
  have lhs:=((slope _ (orbit_centered_time D p y t ny).1).1.differentiableAt le_rfl).hasFDerivAt.comp y (proper_ray_position D p t y)
  have rhs:=((slope _ ny).1.differentiableAt le_rfl).hasFDerivAt.add_const (k*t)
  exact DFunLike.congr_fun (lhs.unique (rhs.congr_of_eventuallyEq eq)) v

/-- If pressure balance holds at the far endpoint of a finite orbit, it gives
the pressure reading in every Cartesian direction at the initial point. -/
theorem pressure_reads_at_orbit_start (G : V→V) (P : V→ℝ) (D Y : Generator 1) (p q y : V) (k t : ℝ)
    (cd : D.field p=0) (cy : Y.field q=0) (rg : puncturedMatched G D Y p q)
    (slope : puncturedPressureSlope P D p k) (ny : y≠p)
    (balance : pressureBalances (pullMetric G) P (properRay D p y t)) :
    ∀ v,fderiv ℝ P y v=dot (divergence (pullMetric G) y) v := by
  intro v
  let R:=linearPart (sphereRotation 0 D.spin) t;let f:=divergence (pullMetric G)
  rw [←finite_ray_pressure_covector P D p y v k t cd slope ny,(pressure_reads_force balance).self_of_nhds.2]
  change dotProduct (f (properRay D p y t)) (Real.exp t • R v)=_
  rw [dotProduct_smul,←smul_dotProduct]
  change dot (Real.exp t • f (properRay D p y t)) (R v)=_
  rw [show Real.exp t • f (properRay D p y t)=_ from finite_ray_force G D Y p q y cd cy rg ny t,dot_preserved]

/-- The corrected inverse identity for the actual pressure covector at F x.
Pressure balance and Gram constancy are supplied at target unit marks only. -/
theorem corrected_inverse_pressure_work (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U T : Mat) (g c k : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (du : U.det=1)
    (ot : T.transpose*T=1) (dt : T.det=1) (sg : Y.spin=g • U.mulVec (basisVector 2)) (sc : D.spin=c • T.mulVec (basisVector 2))
    (data : puncturedLocalPlacement F Y D q) :
    let G:=puncturedPlacementInverse F q
    puncturedPressureSlope P D p k →
    (∀ b∈sphereWorkDomain,let y:=regularShellMark p T b
      (∃ K,gramEnergy G =ᶠ[𝓝 y] fun _=>K) ∧ pressureBalances (pullMetric G) P y) →
    let X:=regularShellMark q U;let Z:=eulerMismatchField F q p;let ell:=inverseRadiusProfile F p q U
    roundAreaIntegral (fun b=>let x:=X b;Real.exp (-3*ell b)*fderiv ℝ P (F x) (fderiv ℝ F x (Z x)))=
      -3*roundAreaIntegral (fun b=>Real.exp (-5*ell b)*dot (Z (X b)) (Z (X b))) := by
  intro G slope stress X Z ell
  have pl:=single_sheet_punctured_placement F Y D q p U T g c cy cd ou du ot dt sg sc data
  obtain ⟨rf,rg,_⟩:=punctured_inverse_calculus F Y D q p pl
  apply Eq.trans _ (corrected_inverse_sphere_work F Y D q p U T g c cy cd ou du ot dt sg sc data (fun b hb=>(stress b hb).1))
  apply setIntegral_congr_fun measurableSet_Icc;intro b _
  let m:=measuredOrbitMap F q p U T c
  have ny:=(rf _ (unit_mark_noncentral q U ou b)).1
  have hb:=(measured_section_value F q p U T c b ot ny).1
  have bal:=(stress (m b) hb).2
  have hit:=measured_unit_return F D q p U T c cd ot dt sc b ny
  have rd:=pressure_reads_at_orbit_start G P D Y p q (F (X b)) k (-ell b) cd cy rg slope ny (hit.symm ▸ bal)
  change Real.sin b.1*(Real.exp (-3*ell b)*fderiv ℝ P (F (X b)) _)=_
  rw [rd]

end
end Ericksen.Plane.Dilation
