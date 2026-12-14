import Ericksen.CylinderTangentWeights
import Ericksen.DiagonalCylinderEquilibrium

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Matrix

/-- The two pitch labels accompany the five ordinary cylinder coefficients. -/
def pitchedWeight : (Fin 5 ⊕ Fin 2) → ℝ := Sum.elim weight (fun _ => -1)

/-- Based dilation acts on each normalized pitch by inverse scale. -/
def scalePitchedModes (t : ℝ) (m : Modes) (p : Fin 2 → ℝ) : (Fin 5 ⊕ Fin 2) → ℝ :=
  Sum.elim (scaleModes t m) (fun j => p j/t)

/-- The actual seven coefficient functions have radial weights -2,-1,+1.
The pitch rates may be distinct and can have either sign. -/
theorem pitched_dilation_generator (m : Modes) (p : Fin 2 → ℝ) (i : Fin 5 ⊕ Fin 2) :
    HasDerivAt (fun t => scalePitchedModes t m p i)
      (pitchedWeight i * Sum.elim m p i) 1 := by
  cases i with
  | inl i => exact dilation_generator m i
  | inr j => simpa [scalePitchedModes,pitchedWeight] using
      (hasDerivAt_const (1:ℝ) (p j)).div (hasDerivAt_id' (1:ℝ)) one_ne_zero

variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable {A : T →ₗ[ℝ] T} (read : T →ₗ[ℝ] ((Fin 5 ⊕ Fin 2) → ℝ))

/-- Spectral interpolation along the enlarged reading, including repeated pitch weights. -/
theorem pitched_project_reading
    (action : ∀ u i, read (A u) i=pitchedWeight i*read u i)
    (s t c : ℝ) (u : T) (i : Fin 5 ⊕ Fin 2) :
    read (projectPair A s t c u) i=c*(pitchedWeight i-s)*(pitchedWeight i-t)*read u i := by
  simp [projectPair,action,Pi.smul_apply,smul_eq_mul]; ring

/-- A faithful equivariant seven-coefficient reading splits the actual tangent
into three weight spaces, even when it is a proper subspace of the seven slots. -/
theorem pitched_tangent_splits (faithful : Function.Injective read)
    (action : ∀ u i, read (A u) i=pitchedWeight i*read u i) (u : T) :
    ∃ x y z : T, u=x+y+z ∧ A x=(-2:ℝ) • x ∧ A y=(-1:ℝ) • y ∧ A z=z := by
  refine ⟨projectPair A (-1) 1 (1/3) u,projectPair A (-2) 1 (-1/2) u,
    projectPair A (-2) (-1) (1/6) u,?_,?_,?_,?_⟩ <;> apply faithful <;> funext i <;>
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,action,pitched_project_reading read action] <;>
    cases i with
    | inl i => fin_cases i <;> norm_num [pitchedWeight,weight]
    | inr i => norm_num [pitchedWeight]

/-- A repeated pitch weight does not create a length-two Jordan chain in any
faithfully and equivariantly read tangent. This holds at every real eigenvalue. -/
theorem pitched_no_jordan_chain (faithful : Function.Injective read)
    (action : ∀ u i, read (A u) i=pitchedWeight i*read u i)
    (u v : T) (k : ℝ) (chain : A u=k • u+v) (eigen : A v=k • v) : v=0 := by
  apply faithful; funext i
  have hu := action u i
  have hv := action v i
  rw [chain,map_add,map_smul] at hu
  rw [eigen,map_smul] at hv
  change k*read u i+read v i=pitchedWeight i*read u i at hu
  change k*read v i=pitchedWeight i*read v i at hv
  have h : (k-pitchedWeight i)*read v i=0 := by linear_combination hv
  simp only [map_zero,Pi.zero_apply]
  rcases mul_eq_zero.mp h with eq|eq
  · rw [sub_eq_zero.mp eq] at hu; linarith
  · exact eq

end
end Ericksen.Plane.CylinderModes
