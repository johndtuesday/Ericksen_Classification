import Ericksen.CylinderCoefficientReadings

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- For any five coefficients the constants in height and angle have no effect
on either longitudinal law or forward transverse closedness. -/
theorem represented_currents_and_closure {b : Box} {α β d p : ℝ}
    (angular : β≠0) (mix : p≠0) {f g η : Field} {m : Modes}
    (rep : Represents b (phaseFactor α β p) f g η m) :
    FixedCurrents b α d p f g η ∧
    (let S := transverse α β d p f g η; Agrees b (dr (axialForce S)) (dz (radialForce S))) := by
  obtain ⟨c,h,hf,hg,he⟩ := rep
  let K := phaseFactor α β p
  let A := fun z : ℝ => m 0+m 1*z
  let B := fun z : ℝ => c+m 2*z
  let G := fun r : ℝ => h+heightMode m r
  have phase : Agrees b η (fun r z => K*A z/r^2+B z) := by
    intro r hr z hz
    rw [he r hr z hz]; dsimp [angleMode,A,B,K]; ring
  have jets (a v z : ℝ) : HasDerivAt (fun t => a+v*t) v z := by
    simpa using ((hasDerivAt_id' z).const_mul v).const_add a
  have second (a v : ℝ) : deriv (fun t => a+v*t)=fun _ => v := funext (fun z => (jets a v z).deriv)
  have smooth (a v z : ℝ) : DifferentiableAt ℝ (fun t => a+v*t) z ∧
      DifferentiableAt ℝ (deriv (fun t => a+v*t)) z := by
    rw [second]; exact ⟨(jets a v z).differentiableAt,differentiableAt_const _⟩
  obtain ⟨rf,ri⟩ := radial_currents b K p f η A B hf phase
  obtain ⟨af,ai⟩ := axial_currents b α d K p f g η A B G hf hg phase
    (fun z _ => smooth _ _ z) (fun z _ => smooth _ _ z)
  have curr : FixedCurrents b α d p f g η := by
    constructor <;> intro r hr z hz
    · rw [agrees_dr rf r hr z hz,af r hr z hz]
      simp [A,B,second,dr]
    · rw [agrees_dr ri r hr z hz,ai r hr z hz]
      simp [A,B,second,dr]
  have dG (r : ℝ) (hr : r∈b.R) : HasDerivAt (deriv G) (-(m 3)/r^2+m 4) r := by
    have nr := (b.positive r hr).ne'
    have localJet : deriv G =ᶠ[𝓝 r] fun s => m 3/s+m 4*s := by
      filter_upwards [b.radialOpen.mem_nhds hr] with s hs
      exact (height_mode_jet m h (b.positive s hs).ne').deriv
    apply HasDerivAt.congr_of_eventuallyEq _ localJet
    convert ((hasDerivAt_const r (m 3)).div (hasDerivAt_id' r) nr).add
      ((hasDerivAt_id' r).const_mul (m 4)) using 1
    simp
  have lap (r : ℝ) (hr : r∈b.R) : radialLap G r=2*m 4 := by
    rw [radialLap,(dG r hr).deriv,show deriv G r=m 3/r+m 4*r from (height_mode_jet m h (b.positive r hr).ne').deriv]
    field_simp [(b.positive r hr).ne']; ring
  obtain ⟨rr,tt,zz,rz⟩ := stress_profiles b angular mix f g η G hf hg phase
  obtain ⟨fr,fz⟩ := force_profiles b β d p K α (m 0) (m 1) (m 2) G _ rr tt zz rz
    (fun r hr => (dG r hr).differentiableAt)
  have constForce : Agrees b (axialForce (transverse α β d p f g η))
      (fun _ _ => d*(2*m 4)+2*β*p*m 2) := by
    intro r hr z hz; rw [fz r hr z hz]; dsimp only; rw [lap r hr]
  refine ⟨curr,?_⟩
  dsimp only
  intro r hr z hz
  rw [agrees_dr constForce r hr z hz,agrees_dz fr r hr z hz]
  simp [dr,dz]

/-- Every represented perturbation satisfies all three algebraic first variations.
This converse concerns the subsystem considered in §H.8.2. -/
theorem represented_traces {b : Box} {α β d p : ℝ} (angular : β≠0) (mix : p≠0)
    {f g η : Field} {m : Modes} (rep : Represents b (phaseFactor α β p) f g η m)
    (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :
    let A := dr f r z; let F := f r z/r; let J := r*dr η r z; let D := dz g r z
    F+A+D=0 ∧ α*A+β*((1+p^2)*F+p*J)+d*D=0 ∧
      α*β*(A+F)+α*d*(A+D)+β*d*((1+p^2)*(F+D)+p*J)=0 := by
  obtain ⟨c,h,hf,hg,he⟩ := rep
  intro A F J D
  dsimp only [A,F,J,D]
  rw [hf r hr z hz,agrees_dr hf r hr z hz,agrees_dr he r hr z hz,agrees_dz hg r hr z hz]
  have nr := (b.positive r hr).ne'
  unfold dr dz radiusMode angleMode
  have dp := ((inverse_square_jet (phaseFactor α β p*(m 0+m 1*z)) nr).add_const (m 2*z)).add_const c
  rw [((hasDerivAt_const r (m 0+m 1*z)).div (hasDerivAt_id' r) nr).deriv,dp.deriv,deriv_const]
  unfold phaseFactor
  constructor
  · field_simp [nr]; ring
  constructor <;> field_simp [nr,angular,mix] <;> ring

end
end Ericksen.Plane.CylinderModes
