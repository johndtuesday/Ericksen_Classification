import Ericksen.FiveCylinderModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- At zero base shear the two fixed angular pressure slopes separate the
radial flux derivative and the axial second derivative at every point. -/
theorem diagonal_currents_separate (b : Box) {α d : ℝ} (na : α≠0) (nd : d≠0)
    (gap : α≠d) (f g η : Field) (curr : FixedCurrents b α d 0 f g η) :
    Agrees b (dr (fun r z=>r^3*dr η r z)) (fun _ _=>0) ∧
    Agrees b (dz (dz η)) (fun _ _=>0) := by
  have fr : forwardRadial 0 f η=fun r z=>r^3*dr η r z := by ext r z; simp [forwardRadial]
  have ir : inverseRadial 0 f η=fun r z=>r^3*dr η r z := by ext r z; simp [inverseRadial]
  have ia : inverseAxial α d 0 f g η=dz η := by ext r z; simp [inverseAxial]
  have sep (r) (hr : r∈b.R) (z) (hz : z∈b.Z) := by
    have h := curr.forward r hr z hz
    have h' := curr.inverse r hr z hz
    rw [fr] at h; rw [ir,ia] at h'
    let L := dr (fun r z=>r^3*dr η r z) r z
    let A := dz (dz η) r z
    change L+r^3*A=0 at h
    change L/α+r^3/d*A=0 at h'
    field_simp [na,nd] at h'
    have elim : (r^3*(α-d))*A=0 := by linear_combination h'-d*h
    have za := (mul_eq_zero.mp elim).resolve_left (mul_ne_zero (pow_ne_zero 3 (b.positive r hr).ne') (sub_ne_zero.mpr gap))
    exact And.intro (show L=0 by simpa [za] using h) za
  exact ⟨fun r hr z hz=>(sep r hr z hz).1,fun r hr z hz=>(sep r hr z hz).2⟩

/-- Integration of the zero radial flux derivative on a connected positive
interval produces the constant and inverse-square phase modes. -/
theorem diagonal_radial_phase (b : Box) (v : ℝ → ℝ)
    (reg : ∀ r∈b.R,DifferentiableAt ℝ v r ∧ DifferentiableAt ℝ (deriv v) r)
    (zero : ∀ r∈b.R,deriv (fun x=>x^3*deriv v x) r=0) :
    ∃ A B : ℝ,∀ r∈b.R,v r=A+B/r^2 := by
  let c := b.r₀^3*deriv v b.r₀
  have flux (r : ℝ) (hr : r∈b.R) : r^3*deriv v r=c :=
    constant_slice b.radialOpen b.radialConnected hr b.radialMark (fun x hx =>
      zero x hx ▸ (((differentiableAt_id.pow 3).mul (reg x hx).2).hasDerivAt :
        HasDerivAt (fun s=>s^3*deriv v s) _ x))
  let B := -c/2
  have flat (r) (hr : r∈b.R) : HasDerivAt (fun x=>v x-B/x^2) 0 r := by
    convert (reg r hr).1.hasDerivAt.sub (inverse_square_jet B (b.positive r hr).ne') using 1
    dsimp [B]
    field_simp [(b.positive r hr).ne']
    linear_combination -flux r hr
  refine ⟨v b.r₀-B/b.r₀^2,B,fun r hr=>?_⟩
  have e := constant_slice b.radialOpen b.radialConnected hr b.radialMark flat
  change v r-B/r^2=v b.r₀-B/b.r₀^2 at e
  linarith

/-- The two angular equilibrium equations on the open box leave exactly
an affine axial function plus an affine axial function divided by r². -/
theorem diagonal_phase_profiles (b : Box) {α d : ℝ} (na : α≠0) (nd : d≠0) (gap : α≠d)
    (f g η : Field) (curr : FixedCurrents b α d 0 f g η)
    (rad : ∀ r∈b.R,∀ z∈b.Z,DifferentiableAt ℝ (fun s=>η s z) r ∧
      DifferentiableAt ℝ (fun s=>dr η s z) r)
    (ax : ∀ r∈b.R,∀ z∈b.Z,DifferentiableAt ℝ (η r) z ∧ DifferentiableAt ℝ (dz η r) z) :
    ∃ c v A B : ℝ,Agrees b η (fun r z=>c+v*z+(A+B*z)/r^2) := by
  obtain ⟨radEq,axEq⟩ := diagonal_currents_separate b na nd gap f g η curr
  have radial (z) (hz : z∈b.Z) := diagonal_radial_phase b (fun r=>η r z)
    (fun r hr=>rad r hr z hz) (fun r hr=>radEq r hr z hz)
  have affine (r) (hr : r∈b.R) := affine_slice b.axialOpen b.axialConnected b.axialMark (η r)
    (fun z hz=>(ax r hr z hz).1) (fun z hz=>by
      have e : deriv (dz η r) z=0 := axEq r hr z hz
      exact e ▸ (ax r hr z hz).2.hasDerivAt)
  have near : ∀ᶠ z in 𝓝[≠] b.z₀,z∈b.Z := nhdsWithin_le_nhds (b.axialOpen.mem_nhds b.axialMark)
  have punct : ∀ᶠ z in 𝓝[≠] b.z₀,z≠b.z₀ := self_mem_nhdsWithin
  obtain ⟨z₁,hz₁,hne⟩ := (near.and punct).exists
  obtain ⟨c₀,A₀,e₀⟩ := radial _ b.axialMark
  obtain ⟨c₁,A₁,e₁⟩ := radial _ hz₁
  dsimp only at e₀ e₁
  let v := (c₁-c₀)/(z₁-b.z₀)
  let B := (A₁-A₀)/(z₁-b.z₀)
  refine ⟨c₀-v*b.z₀,v,A₀-B*b.z₀,B,fun r hr z hz=>?_⟩
  have p := affine r hr z hz
  have p₁ := affine r hr z₁ hz₁
  rw [e₁ r hr,e₀ r hr] at p₁
  rw [e₀ r hr] at p
  have slope : deriv (η r) b.z₀=((c₁+A₁/r^2)-(c₀+A₀/r^2))/(z₁-b.z₀) :=
    (eq_div_iff (sub_ne_zero.mpr hne)).mpr (by linarith)
  dsimp [v,B]
  rw [p,slope]
  field_simp [sub_ne_zero.mpr hne,(b.positive r hr).ne']; ring

end
end Ericksen.Plane.CylinderModes
