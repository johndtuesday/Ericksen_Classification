import Ericksen.CylinderModeDilation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Matrix

/-- Infinitesimal generator of based radial dilation in the five physical slots. -/
def weight : Modes := ![-2,-1,1,-1,1]

/-- Differentiate the actual coefficient dilation at unit scale. -/
theorem dilation_generator (m : Modes) (i : Fin 5) :
    HasDerivAt (fun t => scaleModes t m i) (weight i*m i) 1 := by
  have n : (1:ℝ)≠0 := one_ne_zero
  have first := (hasDerivAt_const (1:ℝ) (m 0)).div ((hasDerivAt_id' (1:ℝ)).pow 2) (pow_ne_zero _ n)
  have inv (j : Fin 5) := (hasDerivAt_const (1:ℝ) (m j)).div (hasDerivAt_id' (1:ℝ)) n
  have pos (j : Fin 5) := (hasDerivAt_id' (1:ℝ)).mul_const (m j)
  fin_cases i <;> simp [scaleModes,weight] <;>
    first | simpa [mul_comm] using first | simpa using inv 1 | simpa using pos 2 |
            simpa using inv 3 | simpa using pos 4

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The two linear reconstruction hypotheses on the tangent of the vanishing
ideal. No basis of T and no smoothness of the actual state set are required. -/
structure TangentReading (A : T →ₗ[ℝ] T) where
  read : T →ₗ[ℝ] Modes
  faithful : Function.Injective read
  radial : ∀ u i, read (A u) i=weight i*read u i

/-- Quadratic spectral interpolation applied within T. -/
def projectPair (A : T →ₗ[ℝ] T) (s t c : ℝ) (u : T) : T :=
  c • (A (A u)-(s+t) • A u+(s*t) • u)

/-- Projection can be checked directly on every coefficient of the physical reading. -/
theorem read_project {A : T →ₗ[ℝ] T} (h : TangentReading A) (s t c : ℝ) (u : T) (i : Fin 5) :
    h.read (projectPair A s t c u) i=c*(weight i-s)*(weight i-t)*h.read u i := by
  simp [projectPair,h.radial,Pi.smul_apply,smul_eq_mul]; ring

/-- Every tangent vector splits within T into eigenvectors of weights -2, -1, +1.
The subspaces are allowed to be zero. -/
theorem tangent_splits {A : T →ₗ[ℝ] T} (h : TangentReading A) (u : T) :
    ∃ x y z : T, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z := by
  refine ⟨projectPair A (-1) 1 (1/3) u,projectPair A (-2) 1 (-1/2) u,
    projectPair A (-2) (-1) (1/6) u,?_,?_,?_,?_⟩ <;> apply h.faithful <;> funext i <;>
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.radial,read_project] <;>
    fin_cases i <;> norm_num [weight]

/-- A radial eigendirection with any other real weight is zero. -/
theorem no_other_weight {A : T →ₗ[ℝ] T} (h : TangentReading A) {k : ℝ}
    (two : k≠ -2) (one : k≠ -1) (pos : k≠1) {u : T} (eigen : A u=k • u) : u=0 := by
  apply h.faithful; funext i
  have eq := h.radial u i
  rw [eigen,map_smul] at eq
  change k*h.read u i=weight i*h.read u i at eq
  have nz : k≠weight i := by fin_cases i <;> first | exact two | exact one | exact pos
  have prod : (k-weight i)*h.read u i=0 := by linear_combination eq
  simpa using (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nz)

/-- The bracket identity BA - AB = B lowers radial weight by one. -/
theorem axial_lowers (A B : T →ₗ[ℝ] T) (bracket : ∀ u, B (A u)-A (B u)=B u)
    {k : ℝ} {u : T} (eigen : A u=k • u) : A (B u)=(k-1) • B u := by
  have eq := bracket u
  rw [eigen,map_smul] at eq
  rw [sub_smul,one_smul]
  exact (sub_eq_iff_eq_add.mp eq).symm ▸ (by abel)

/-- Axial differentiation kills the lowest and the positive radial weights. -/
theorem axial_kills_extremes {A : T →ₗ[ℝ] T} (h : TangentReading A) (B : T →ₗ[ℝ] T)
    (bracket : ∀ u, B (A u)-A (B u)=B u) {u : T} (eigen : A u=(-2:ℝ) • u ∨ A u=u) :
    B u=0 := by
  rcases eigen with low|high
  · exact no_other_weight h (by norm_num) (by norm_num) (by norm_num) (axial_lowers A B bracket low)
  · have plus : A u=(1:ℝ) • u := by simpa using high
    exact no_other_weight h (by norm_num) (by norm_num) (by norm_num) (axial_lowers A B bracket plus)

/-- On the whole ideal tangent, B² vanishes. The reading need only be injective
and intertwine A with the five weights, so further physical equations may cut down T. -/
theorem axial_square_zero {A : T →ₗ[ℝ] T} (h : TangentReading A) (B : T →ₗ[ℝ] T)
    (bracket : ∀ u, B (A u)-A (B u)=B u) (u : T) : B (B u)=0 := by
  obtain ⟨x,y,z,split,hx,hy,hz⟩ := tangent_splits h u
  have mid : A (B y)=(-2:ℝ) • B y := by convert axial_lowers A B bracket hy using 1; norm_num
  have bx := axial_kills_extremes h B bracket (.inl hx)
  have bz := axial_kills_extremes h B bracket (.inr hz)
  have byy := axial_kills_extremes h B bracket (.inl mid)
  simp only [split,map_add,bx,bz,map_zero,byy,add_zero]

end
end Ericksen.Plane.CylinderModes
