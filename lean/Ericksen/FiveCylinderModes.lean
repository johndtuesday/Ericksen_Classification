import Ericksen.CylinderTransverseModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Topology Filter Matrix

/-- The independent coefficient slots are the constant and axial terms of A,
the axial term of B, and the logarithmic and quadratic height terms. -/
abbrev Modes := Fin 5 → ℝ

def radiusMode (m : Modes) : Field := fun r z => (m 0+m 1*z)/r

def angleMode (K : ℝ) (m : Modes) : Field := fun r z => K*(m 0+m 1*z)/r^2+m 2*z

def heightMode (m : Modes) (r : ℝ) := m 3*Real.log r+m 4*r^2/2

/-- The two constants are the infinitesimal angular and axial target origins. -/
def Represents (b : Box) (K : ℝ) (f g η : Field) (m : Modes) :=
  ∃ c h : ℝ, Agrees b f (radiusMode m) ∧ Agrees b g (fun r _ => h+heightMode m r) ∧
    Agrees b η (fun r z => angleMode K m r z+c)

/-- Assemble the linearized trace relations, the two longitudinal divergence equations
and forward transverse closedness on one open rectangle. -/
theorem five_modes (b : Box) {α β d p : ℝ} (angular : β≠0) (nd : d≠0) (mix : p≠0)
    (f g η : Field)
    (radial : ∀ r∈b.R, ∀ z∈b.Z, HasDerivAt (fun s => f s z) (-(f r z/r)) r)
    (height : ∀ r∈b.R, ∀ z∈b.Z, HasDerivAt (g r) 0 z)
    (phase : ∀ r∈b.R, ∀ z∈b.Z, HasDerivAt (fun s => η s z) (-2*phaseFactor α β p*f r z/r^2) r)
    (smoothRadius : ∀ z∈b.Z, AnalyticAt ℝ (f b.r₀) z)
    (smoothPhase : ∀ z∈b.Z, AnalyticAt ℝ (η b.r₀) z)
    (smoothHeight : ∀ r∈b.R, AnalyticAt ℝ (fun t => g t b.z₀) r)
    (currents : FixedCurrents b α d p f g η)
    (closed : let S := transverse α β d p f g η
      Agrees b (dr (axialForce S)) (dz (radialForce S))) :
    ∃ m : Modes, Represents b (phaseFactor α β p) f g η m := by
  let K := phaseFactor α β p
  let A := fun z => b.r₀*f b.r₀ z
  let B := fun z => η b.r₀ z-K*A z/b.r₀^2
  let G := fun r => g r b.z₀
  obtain ⟨hf,hg,he⟩ := separated_profiles b K f g η radial height phase
  have ja (z : ℝ) (hz : z∈b.Z) : AnalyticAt ℝ A z := analyticAt_const.mul (smoothRadius z hz)
  have jb (z : ℝ) (hz : z∈b.Z) : AnalyticAt ℝ B z := by
    change AnalyticAt ℝ (fun t => η b.r₀ t-K*A t/b.r₀^2) z
    simp only [div_eq_mul_inv]; exact (smoothPhase z hz).sub ((analyticAt_const.mul (ja z hz)).mul analyticAt_const)
  obtain ⟨a,v,c,w,ax⟩ := affine_axial_profiles b nd mix f g η A B G currents hf hg he
    (fun z hz => ⟨(ja z hz).differentiableAt,(ja z hz).deriv.differentiableAt⟩)
    (fun z hz => ⟨(jb z hz).differentiableAt,(jb z hz).deriv.differentiableAt⟩)
  have af : Agrees b f (fun r z => (a+v*z)/r) := by
    intro r hr z hz; calc
      f r z = A z/r := hf r hr z hz
      _ = _ := by rw [(ax z hz).1]
  have ae : Agrees b η (fun r z => K*(a+v*z)/r^2+(c+w*z)) := by
    intro r hr z hz; calc
      η r z = K*A z/r^2+B z := he r hr z hz
      _ = _ := by rw [(ax z hz).1,(ax z hz).2]
  obtain ⟨rr,tt,zz,rz⟩ := stress_profiles b angular mix f g η G af hg ae
  obtain ⟨fr,fz⟩ := force_profiles b β d p K α a v w G _ rr tt zz rz
    (fun r hr => (smoothHeight r hr).deriv.differentiableAt)
  obtain ⟨L,E,h,gg⟩ := closed_force_profile b _ d (2*β*p*w) nd G fr fz closed
    (fun r hr => ⟨(smoothHeight r hr).differentiableAt,(smoothHeight r hr).deriv.differentiableAt,
      (smoothHeight r hr).deriv.deriv.differentiableAt⟩)
  refine ⟨![a,v,w,L,E],c,h,af,?_,?_⟩
  · intro r hr z hz; change g r z=h+(L*Real.log r+E*r^2/2)
    calc
      g r z = G r := hg r hr z hz
      _ = _ := by rw [gg r hr]; ring
  · intro r hr z hz; change η r z=K*(a+v*z)/r^2+w*z+c
    rw [ae r hr z hz]; ring

/-- Entry curves at each mark of a linearization with fixed physical volume
and stretch traces. The curves may be chosen separately at different marks. -/
def FixedBlock (α β d p : ℝ) (f g η : Field) (r z : ℝ) : Prop :=
  ∃ x u y h v k l : ℝ → ℝ,
    BlockJet p (dr f r z) (f r z/r) (r*dr η r z) (dz f r z) (r*dz η r z)
      (dr g r z) (dz g r z) x u y h v k l ∧
    (∀ᶠ t in 𝓝 (0:ℝ), h t*(x t*l t-u t*k t)=1) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), firstTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)=α+β*(1+p^2)+d) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), secondTrace α β d (x t) (u t) (y t) (h t) (v t) (k t) (l t)=α*β+α*d+β*d*(1+p^2))

/-- The local five-mode restriction, starting with fixed invariant germs of the
cylindrical Jacobian and the original linearized pressure laws. -/
theorem five_modes_of_invariants (b : Box) {α β d p : ℝ}
    (gap : axialGap α β d p≠0) (angular : β≠0) (nd : d≠0) (mix : p≠0)
    (f g η : Field)
    (blocks : ∀ r∈b.R, ∀ z∈b.Z, FixedBlock α β d p f g η r z)
    (regular : ∀ r∈b.R, ∀ z∈b.Z, DifferentiableAt ℝ (fun s => f s z) r ∧
      DifferentiableAt ℝ (g r) z ∧ DifferentiableAt ℝ (fun s => η s z) r)
    (smoothRadius : ∀ z∈b.Z, AnalyticAt ℝ (f b.r₀) z)
    (smoothPhase : ∀ z∈b.Z, AnalyticAt ℝ (η b.r₀) z)
    (smoothHeight : ∀ r∈b.R, AnalyticAt ℝ (fun t => g t b.z₀) r)
    (currents : FixedCurrents b α d p f g η)
    (closed : let S := transverse α β d p f g η
      Agrees b (dr (axialForce S)) (dz (radialForce S))) :
    ∃ m : Modes, Represents b (phaseFactor α β p) f g η m := by
  have rows (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :
      dr f r z = -(f r z/r) ∧ dz g r z=0 ∧ r*dr η r z = -2*phaseFactor α β p*(f r z/r) := by
    obtain ⟨x,u,y,h,v,k,l,j,v₀,t₁,t₂⟩ := blocks r hr z hz
    exact fixed_invariants j gap angular mix v₀ t₁ t₂
  apply five_modes b angular nd mix f g η _ _ _ smoothRadius smoothPhase smoothHeight currents closed
  · intro r hr z hz; exact (rows r hr z hz).1 ▸ (regular r hr z hz).1.hasDerivAt
  · intro r hr z hz; exact (rows r hr z hz).2.1 ▸ (regular r hr z hz).2.1.hasDerivAt
  · intro r hr z hz
    have eq := (rows r hr z hz).2.2
    have nr := (b.positive r hr).ne'
    have dη : dr η r z = -2*phaseFactor α β p*f r z/r^2 := by
      field_simp [nr] at eq ⊢; linear_combination eq
    exact dη ▸ (regular r hr z hz).2.2.hasDerivAt

end
end Ericksen.Plane.CylinderModes
