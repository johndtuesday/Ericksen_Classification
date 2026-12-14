import Ericksen.SpinShellVolume

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Transport along a finite orbit segment. Pressure with slope k gains
k times the travel time. The log-radius component of a commuting field is
constant. Both conclusions use physical data along the whole segment. -/
theorem finite_orbit_pressure_readings (Z : V→V) (P : V→ℝ) (Y : Generator 1) (q : V) (γ : ℝ→V) (a k : ℝ)
    (cy : Y.field q=0) (path : ∀ t∈uIcc 0 a,HasDerivAt γ (Y.field (γ t)) t)
    (reg : ∀ t∈uIcc 0 a,γ t≠q ∧ DifferentiableAt ℝ Z (γ t) ∧ DifferentiableAt ℝ P (γ t))
    (law : ∀ t∈uIcc 0 a,fderiv ℝ Z (γ t) (Y.field (γ t))=Z (γ t)+Y.rotation (Z (γ t)) ∧ fderiv ℝ P (γ t) (Y.field (γ t))=k) :
    P (γ a)=P (γ 0)+k*a ∧ logRadialComponent Z q (γ a)=logRadialComponent Z q (γ 0) := by
  have dp (t) (ht : t∈uIcc 0 a) : HasDerivAt (P ∘ γ) k t:=(law t ht).2 ▸ (reg t ht).2.2.hasFDerivAt.comp_hasDerivAt t (path t ht)
  have dz (t) (ht : t∈uIcc 0 a) : HasDerivAt (logRadialComponent Z q ∘ γ) 0 t:=by
    let r:=γ t-q;let z:=Z (γ t)
    have dr:=(path t ht).sub_const q
    have ds:=(reg t ht).2.1.hasFDerivAt.comp_hasDerivAt t (path t ht)
    rw [(law t ht).1] at ds
    rw [proper_centered_velocity Y q _ cy] at dr
    have jet:=fun (v w : V)=>show dot (v+Y.rotation v) w+dot v (w+Y.rotation w)=2*dot v w by
      change dotProduct _ _+dotProduct _ _=2*dotProduct _ _
      rw [add_dotProduct,dotProduct_add];have sk:=Y.skew v w;change dotProduct _ _+dotProduct _ _=0 at sk;linarith only [sk]
    have b:=sphere_pairing_jet dr dr
    have c:=sphere_pairing_jet dr ds
    have nz : dot r r≠0:=fun eq=>(reg t ht).1 (sub_eq_zero.mp (dotProduct_self_eq_zero.mp eq))
    have v:=c.div b nz
    apply v.congr_deriv
    change ((dot (r+Y.rotation r) z+dot r (z+Y.rotation z))*dot r r-dot r z*(dot (r+Y.rotation r) r+dot r (r+Y.rotation r)))/_=0
    rw [jet,jet];ring
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt dp intervalIntegrable_const
  have f:=intervalIntegral.integral_eq_sub_of_hasDerivAt dz intervalIntegrable_const
  simp [Function.comp_def] at e f
  exact ⟨by linarith,by linarith⟩

/-- The actual inverse radius and pressure profile are evaluated at the
same Cartesian unit-section mark, with pressure pulled back by G. -/
def inverseRadiusProfile (G : V→V) (q p : V) (T : Mat) (z : ℝ×ℝ) :=
  centeredLogRadius q (G (regularShellMark p T z))

/-- Physical source pressure read on the target unit section by the inverse. -/
def inversePressureProfile (G : V→V) (P : V→ℝ) (p : V) (T : Mat) (z : ℝ×ℝ) :=
  P (G (regularShellMark p T z))

/-- Any single-valued Cartesian observable read on the target section has
identical endpoint values at the two edges of the longitude interval. -/
theorem section_observable_period (Q : V→ℝ) (p : V) (T : Mat) (s : ℝ) :
    Q (regularShellMark p T (s,2*Real.pi))=Q (regularShellMark p T (s,0)) := by
  have e:=polar_frame_period s 0
  simp only [zero_add] at e
  simp only [regularShellMark,shellPoint,e]

/-- Deriving both pointwise integrand comparisons from a local inverse and
a finite source orbit, from its unit representative to the inverse target
mark. The inverse log radius serves as the signed time along that segment. -/
theorem inverse_section_transport (F G : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V)
    (U T : Mat) (c k : ℝ) (a b : ℝ×ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (ot : T.transpose*T=1)
    (dt : T.det=1) (spin : D.spin=c • T.mulVec (basisVector 2)) :
    let x:=G (regularShellMark p T b);let u:=inverseRadiusProfile G q p T;let h:=inversePressureProfile G P p T
    let Z:=eulerMismatchField F q p
    F x=regularShellMark p T b → DifferentiableAt ℝ G (F x) → G ∘ F =ᶠ[𝓝 x] id →
    DifferentiableAt ℝ u b →
    ∀ γ : ℝ→V,γ 0=regularShellMark q U a → γ (u b)=x →
    (∀ t∈uIcc 0 (u b),let y:=γ t;HasDerivAt γ (Y.field y) t ∧ y≠q ∧
      ContDiffAt ℝ 2 F y ∧ DifferentiableAt ℝ P y ∧
      (∀ᶠ v in 𝓝 y,(chartJac F v).det=1 ∧ fderiv ℝ F v (Y.field v)=D.field (F v)) ∧ fderiv ℝ P y (Y.field y)=k) →
    P (regularShellMark q U a)=h b-k*u b ∧ unitRadialComponent Z q U a=azimuthDerivative c u b := by
  intro x u h Z hit dg inv du γ start stop seg
  have e:=finite_orbit_pressure_readings Z P Y q γ (u b) k cy (fun t ht=>(seg t ht).1)
    (fun t ht=>⟨(seg t ht).2.1,(euler_mismatch_regular F q p _ (seg t ht).2.2.1).differentiableAt le_rfl,(seg t ht).2.2.2.1⟩)
    (fun t ht=>⟨euler_mismatch_transport F Y D q p _ cy cd (seg t ht).2.2.1
      ((seg t ht).2.2.2.2.1.mono fun _ j=>j.1) ((seg t ht).2.2.2.2.1.mono fun _ j=>j.2),(seg t ht).2.2.2.2.2⟩)
  rw [stop,start,radial_component_at_unit Z q U ou a] at e
  have enddata:=seg (u b) right_mem_uIcc
  rw [stop] at enddata
  have jet:=inverse_angular_radius_reading F G Y D q p T c b x cy cd ot dt spin hit enddata.2.1
    (enddata.2.2.1.differentiableAt (by decide)) dg inv enddata.2.2.2.2.1.self_of_nhds.1 enddata.2.2.2.2.1.self_of_nhds.2
  have row:=(longitude_profile_jet u b du).deriv
  change c*deriv (fun t=>u (b.1,t)) b.2=logRadialComponent Z q x at jet
  rw [row] at jet
  exact ⟨by change _=P x-k*u b;linarith only [e.1],e.2.symm.trans jet.symm⟩

end
end Ericksen.Plane.Dilation
