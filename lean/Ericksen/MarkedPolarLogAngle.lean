import Ericksen.PolarLogShellTransfer
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A common left half-plane for the two transverse line angles. Its C²
regularity and forcing constant are uniform in the domain of angular labels. -/
def PoleLogAngleEstimate {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (h : ℝ) (i : Fin 3) : Prop :=
  ∃ l₀ K : ℝ, 0≤K ∧ ∀ p : P,p 0<l₀ → ∀ j,j≠i →
    ContDiffAt ℝ 2 (poleFixedAngle g h j) p ∧ ‖poleFixedAngle g h j p‖=1 ∧
      ‖poleLogForcing (poleFixedAngle g h j) p‖≤K*Real.exp (2*p 0)

/-- One physical Cartesian cap supplies the same cutoff and forcing constant
on all planes of the selected sign whose absolute height is at least m.
The estimate holds on each entire lifted angular cover. -/
theorem pole_log_angle_on_slabs {d c q U w S e s i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (cap : PoleCartesianAngleCap g e i s) (m : ℝ) (pm : 0<m) :
    ∃ l₀ K : ℝ,0≤K ∧ ∀ h : ℝ,0<Real.cos e*h → m≤|h| → ∀ p : P,p 0<l₀ → ∀ j,j≠i →
      ContDiffAt ℝ 2 (poleFixedAngle g h j) p ∧ ‖poleFixedAngle g h j p‖=1 ∧
        ‖poleLogForcing (poleFixedAngle g h j) p‖≤K*Real.exp (2*p 0) := by
  obtain ⟨r,pr,_,B,pB,estimate⟩ := cap
  refine ⟨Real.log (r*m),B/m^2,by positivity,?_⟩
  intro h side mh p left j hj
  obtain ⟨t,z,mark,rad,small⟩ := pole_log_shell_representative w e h m side pm mh p
  let y := p+poleLogShift w t
  let b := Real.exp t*h
  change ![y 0,y 1,b]=poleUnitLabel z.val at mark
  change poleSideRadius z=Real.exp (y 0) at rad
  change Real.exp (y 0)≤Real.exp (p 0)/m at small
  have sm : poleSideRadius z≤r := by
    rw [rad];apply small.trans
    exact (div_le_iff₀ pm).mpr ((Real.lt_log_iff_exp_lt (mul_pos pr pm)).mp left).le
  obtain ⟨nz,_,bounded⟩ := estimate z sm j hj
  rw [←mark] at nz bounded
  obtain ⟨reg,unit,forcing⟩ := pole_fixed_angle_jet g pos inj j b y nz
  have eq := pole_fixed_angle_translate g pos inj H j h t
  rw [eq]
  refine ⟨reg.comp p (contDiffAt_id.add contDiffAt_const),unit,?_⟩
  rw [pole_log_forcing_translate _ _ reg,forcing,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (2*y 0)*B := mul_le_mul_of_nonneg_left bounded (Real.exp_pos _).le
    _ ≤ _ := by
      rw [two_mul,Real.exp_add,two_mul,Real.exp_add]
      have sq := mul_self_le_mul_self (Real.exp_pos _).le small
      calc
        _ ≤ (Real.exp (p 0)/m * (Real.exp (p 0)/m))*B := mul_le_mul_of_nonneg_right sq pB
        _ = _ := by ring

/-- At either genuine pole the physical hypotheses give the archived
unit-height log-plane estimate, including C² regularity and unit modulus. -/
theorem pole_physical_log_angle {d c q U w S e s δ B i} (pos : ∀ j,0<d j)
    (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U w S)
    (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) : PoleLogAngleEstimate g (Real.cos e) i := by
  obtain ⟨l,K,pK,h⟩ := pole_log_angle_on_slabs g pos inj H (pole_endpoint_cartesian_angle pos inj g H pole E L) 1 zero_lt_one
  refine ⟨l,K,pK,h _ ?_ ?_⟩ <;> rcases pole with rfl|rfl <;> simp

/-- From an actual normalized fully twisting mark, construct a reciprocal
development with a nonextendible genuine pole and the forced physical
log-plane estimate for both transverse principal lines. -/
theorem marked_polar_log_angle {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S),
        PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧
          PoleLogAngleEstimate g (Real.cos e) i := by
  obtain ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,_⟩ :=
    marked_polar_projector_alignment pos inj D Y q cd cy f unit off law twist
  have dp (j) := inv_pos.mpr (pos j)
  have di : Function.Injective (fun j => (d j)⁻¹) := fun _ _ h => inj (inv_injective h)
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,H,E,i,s,δ,B,L,
    pole_physical_log_angle dp di g H pole E L⟩

end
end Ericksen.Plane.Dilation
