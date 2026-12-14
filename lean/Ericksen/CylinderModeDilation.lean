import Ericksen.FiveCylinderModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Topology Filter Matrix

/-- Radial dilation on the five physical coefficient slots. -/
def scaleModes (ρ : ℝ) (m : Modes) : Modes := ![m 0/ρ^2,m 1/ρ,ρ*m 2,m 3/ρ,ρ*m 4]

/-- Dilation transports the three physical perturbations with only an additive axial
origin arising from the logarithm. This computes all five weights from the fields. -/
theorem fields_under_dilation (K : ℝ) (m : Modes) {ρ r : ℝ} (hl : 0<ρ) (hr : 0<r) (z : ℝ) :
    radiusMode m (ρ*r) (ρ*z)/ρ = radiusMode (scaleModes ρ m) r z ∧
    angleMode K m (ρ*r) (ρ*z) = angleMode K (scaleModes ρ m) r z ∧
    heightMode m (ρ*r)/ρ = heightMode (scaleModes ρ m) r+m 3*Real.log ρ/ρ := by
  simp [radiusMode,angleMode,heightMode,scaleModes,Real.log_mul hl.ne' hr.ne']
  constructor
  · field_simp [hl.ne',hr.ne']; ring
  constructor <;> field_simp [hl.ne',hr.ne'] <;> ring

/-- The axial translation moves only the constant term of A, modulo the angular origin. -/
theorem fields_under_translation (K : ℝ) (m : Modes) (s r z : ℝ) :
    let n : Modes := ![m 0+s*m 1,m 1,m 2,m 3,m 4]
    radiusMode m r (z+s)=radiusMode n r z ∧
    angleMode K m r (z+s)=angleMode K n r z+m 2*s ∧ heightMode m r=heightMode n r := by
  dsimp [radiusMode,angleMode,heightMode]; constructor
  · ring
  constructor <;> ring

/-- A constant-shifted logarithmic/quadratic profile has derivative L/r+Er. -/
theorem height_mode_jet (m : Modes) (h : ℝ) {r : ℝ} (nr : r≠0) :
    HasDerivAt (fun s => h+heightMode m s) (m 3/r+m 4*r) r := by
  convert (((Real.hasDerivAt_log nr).const_mul (m 3)).add
    ((((hasDerivAt_id' r).pow 2).const_mul (m 4)).div_const 2)).const_add h using 1
  field_simp; ring

/-- Two height profiles agreeing up to axial origins on any open positive interval
have identical logarithmic and quadratic coefficients. -/
theorem height_coefficients (b : Box) (m n : Modes) (h k : ℝ)
    (agree : ∀ r∈b.R, h+heightMode m r=k+heightMode n r) : m 3=n 3 ∧ m 4=n 4 := by
  have first (r : ℝ) (hr : r∈b.R) : m 3 + m 4*r^2=n 3+n 4*r^2 := by
    have eq : (fun s => h+heightMode m s) =ᶠ[𝓝 r] fun s => k+heightMode n s :=
      Filter.mem_of_superset (b.radialOpen.mem_nhds hr) (fun _ hs => agree _ hs)
    have nr := (b.positive r hr).ne'
    have derivs := eq.deriv_eq
    rw [(height_mode_jet m h nr).deriv,(height_mode_jet n k nr).deriv] at derivs
    field_simp [nr] at derivs
    linear_combination derivs
  have eq : (fun s => m 3+m 4*s^2) =ᶠ[𝓝 b.r₀] fun s => n 3+n 4*s^2 :=
    Filter.mem_of_superset (b.radialOpen.mem_nhds b.radialMark) (fun _ hs => first _ hs)
  have jet (v : Modes) := ((((hasDerivAt_id' b.r₀).pow 2).const_mul (v 4)).const_add (v 3)).deriv
  have dh := eq.deriv_eq
  rw [jet m,jet n] at dh
  have nr := b.positive _ b.radialMark
  have e : m 4=n 4 := by
    have zero : (m 4-n 4)*b.r₀=0 := by linear_combination dh/2
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nr.ne')
  have h₀ := first _ b.radialMark
  rw [e] at h₀
  exact ⟨by linarith,e⟩

/-- On an arbitrary based rectangle the five physical coefficients are unique even
when the two target origins are chosen independently. -/
theorem representation_unique {b : Box} {K : ℝ} {f g η : Field} {m n : Modes}
    (first : Represents b K f g η m) (second : Represents b K f g η n) : m=n := by
  obtain ⟨c,h,fr,fg,fe⟩ := first
  obtain ⟨c',h',sr,sg,se⟩ := second
  have nr := (b.positive _ b.radialMark).ne'
  have line (z : ℝ) (hz : z∈b.Z) : m 0+m 1*z=n 0+n 1*z :=
    (div_left_inj' nr).mp ((fr _ b.radialMark z hz).symm.trans (sr _ b.radialMark z hz))
  have localLine : (fun z => m 0+m 1*z) =ᶠ[𝓝 b.z₀] fun z => n 0+n 1*z :=
    Filter.mem_of_superset (b.axialOpen.mem_nhds b.axialMark) (fun _ hz => line _ hz)
  have lin (a v : ℝ) := (((hasDerivAt_id' b.z₀).const_mul v).const_add a).deriv
  have dlin := localLine.deriv_eq
  rw [lin,lin] at dlin
  have v : m 1=n 1 := by simpa using dlin
  have base := line _ b.axialMark
  rw [v] at base
  have a : m 0=n 0 := by linarith
  have localAngle : (fun z => c+m 2*z) =ᶠ[𝓝 b.z₀] fun z => c'+n 2*z := by
    filter_upwards [b.axialOpen.mem_nhds b.axialMark] with z hz
    have he := (fe _ b.radialMark z hz).symm.trans (se _ b.radialMark z hz)
    simp only [angleMode,a,v] at he
    linarith
  have de := localAngle.deriv_eq
  rw [lin,lin] at de
  obtain ⟨l,e⟩ := height_coefficients b m n h h' (fun r hr =>
    (fg r hr _ b.axialMark).symm.trans (sg r hr _ b.axialMark))
  funext i
  fin_cases i <;> first | exact a | exact v | simpa using de | exact l | exact e

/-- The polynomial tangent equations suffice at singular sets. No path of exact
solutions realizing a specified infinitesimal vector is required. -/
theorem unique_modes_of_linearized_system (b : Box) {α β d p : ℝ}
    (gap : axialGap α β d p≠0) (angular : β≠0) (nd : d≠0) (mix : p≠0)
    (f g η : Field)
    (rows : ∀ r∈b.R, ∀ z∈b.Z, let A := dr f r z; let F := f r z/r
      let J := r*dr η r z; let D := dz g r z
      F+A+D=0 ∧ α*A+β*((1+p^2)*F+p*J)+d*D=0 ∧
      α*β*(A+F)+α*d*(A+D)+β*d*((1+p^2)*(F+D)+p*J)=0)
    (regular : ∀ r∈b.R, ∀ z∈b.Z, DifferentiableAt ℝ (fun s => f s z) r ∧
      DifferentiableAt ℝ (g r) z ∧ DifferentiableAt ℝ (fun s => η s z) r)
    (smoothRadius : ∀ z∈b.Z, AnalyticAt ℝ (f b.r₀) z)
    (smoothPhase : ∀ z∈b.Z, AnalyticAt ℝ (η b.r₀) z)
    (smoothHeight : ∀ r∈b.R, AnalyticAt ℝ (fun t => g t b.z₀) r)
    (currents : FixedCurrents b α d p f g η)
    (closed : let S := transverse α β d p f g η
      Agrees b (dr (axialForce S)) (dz (radialForce S))) :
    ∃! m : Modes, Represents b (phaseFactor α β p) f g η m := by
  have point (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :=
    trace_elimination gap angular mix (rows r hr z hz).1 (rows r hr z hz).2.1 (rows r hr z hz).2.2
  have phase (r : ℝ) (hr : r∈b.R) (z : ℝ) (hz : z∈b.Z) :
      dr η r z= -2*phaseFactor α β p*f r z/r^2 := by
    have eq := (point r hr z hz).2.2
    have nr := (b.positive r hr).ne'
    field_simp [nr] at eq ⊢; linear_combination eq
  obtain ⟨m,hm⟩ := five_modes b angular nd mix f g η
    (fun r hr z hz => (point r hr z hz).1 ▸ (regular r hr z hz).1.hasDerivAt)
    (fun r hr z hz => (point r hr z hz).2.1 ▸ (regular r hr z hz).2.1.hasDerivAt)
    (fun r hr z hz => phase r hr z hz ▸ (regular r hr z hz).2.2.hasDerivAt)
    smoothRadius smoothPhase smoothHeight currents closed
  exact ⟨m,hm,fun _ hn => representation_unique hn hm⟩

end
end Ericksen.Plane.CylinderModes
