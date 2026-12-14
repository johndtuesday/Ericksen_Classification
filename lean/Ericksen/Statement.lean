import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Notation

namespace Ericksen.Local
noncomputable section
open Matrix Set
open scoped ContDiff
abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Pair := Fin 2 → ℝ

structure Material where
  coords : V
structure Current where
  coords : V

def basisVector {n : ℕ} (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0
def dot (v w : V) : ℝ := ∑ i, v i * w i

/-- The derivative between the two named Cartesian coordinate spaces. -/
def gradient (χ : Material → Current) (X : V) : Mat := fun i j =>
  (fderiv ℝ (fun q : V => (χ ⟨q⟩).coords) X (basisVector j)) i

structure Chart where
  source : Set V
  target : Set V
  openSource : IsOpen source
  openTarget : IsOpen target
  base : Material
  hasBase : base.coords ∈ source
  place : Material → Current
  inverse : Current → Material
  mapsTo : ∀ x ∈ source, (place ⟨x⟩).coords ∈ target
  inverseMapsTo : ∀ y ∈ target, (inverse ⟨y⟩).coords ∈ source
  leftInv : ∀ x ∈ source, inverse (place ⟨x⟩) = ⟨x⟩
  rightInv : ∀ y ∈ target, place (inverse ⟨y⟩) = ⟨y⟩
  smooth : ContDiffOn ℝ ∞ (fun x : V => (place ⟨x⟩).coords) source
  smoothInverse : ContDiffOn ℝ ∞ (fun y : V => (inverse ⟨y⟩).coords) target
  oriented : ∀ x ∈ source, 0 < (gradient place x).det

def jacobian (c : Chart) (X : Material) := (gradient c.place X.coords).det
def materialMetric (v w : V) := dot v w
def pulledMetric (c : Chart) (X : Material) (v w : V) :=
  dot ((gradient c.place X.coords).mulVec v) ((gradient c.place X.coords).mulVec w)

def near (U : Set V) (x : V) (P : V → Prop) : Prop :=
  ∃ N : Set V, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ∀ y ∈ N, P y

def isochoric (c : Chart) : Prop := near c.source c.base.coords fun x => jacobian c ⟨x⟩ = 1

def spatialB (c : Chart) (y : V) : Mat :=
  let F := gradient c.place (c.inverse ⟨y⟩).coords
  F * F.transpose

def tr (B : Mat) : ℝ := ∑ i, B i i

def tracePair (B : Mat) : Pair := ![tr B, tr B.adjugate]

def elastic (c : Chart) (W : Pair → ℝ) (y : V) : Mat :=
  let B := spatialB c y
  let dW := fderiv ℝ W (tracePair B)
  (2 * dW (basisVector 0)) • B - (2 * dW (basisVector 1)) • B.adjugate

def divergence (T : V → Mat) (y : V) : V := fun i =>
  ∑ j, fderiv ℝ (fun q => T q i j) y (basisVector j)

def incompressible (c : Chart) : Prop :=
  isochoric c ∧ ∀ (Ω : Set Pair) (W : Pair → ℝ), IsOpen Ω →
    tracePair (spatialB c (c.place c.base).coords) ∈ Ω → ContDiffOn ℝ 3 W Ω →
    ∃ p : V → ℝ, near c.target (c.place c.base).coords fun y =>
      tracePair (spatialB c y) ∈ Ω ∧ DifferentiableAt ℝ p y ∧
      ∀ i, divergence (elastic c W) y i = fderiv ℝ p y (basisVector i)

def invariants (F : Mat) : V :=
  let C := F.transpose * F
  ![tr C, tr C.adjugate, F.det]

def nominal (c : Chart) (W : V → ℝ) (x : V) : Mat := fun i j =>
  fderiv ℝ (fun F : Fin 3 → V => W (invariants (Matrix.of F))) (gradient c.place x)
    (fun k l => if k = i ∧ l = j then 1 else 0)

def compressible (c : Chart) : Prop :=
  ∀ (Ω : Set V) (W : V → ℝ), IsOpen Ω → invariants (gradient c.place c.base.coords) ∈ Ω →
    ContDiffOn ℝ ∞ W Ω → near c.source c.base.coords fun x =>
      invariants (gradient c.place x) ∈ Ω ∧ divergence (nominal c W) x = 0

structure Motion where
  Q : Mat
  orthogonal : Q.transpose * Q = 1
  offset : V

def Motion.act (m : Motion) (x : V) : V := m.Q.mulVec x + m.offset

def cyl (r θ z : ℝ) : V := ![r * Real.cos θ, r * Real.sin θ, z]

def spherical (r θ φ : ℝ) : V :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Each row uses the same parameter point in a source and a current development. -/
inductive Family where
  | affine (L : Mat) (b : V) (h : L.det = 1)
  | planeCylinder (α β γ d : ℝ) (h : α * β ≠ 0)
  | cylinderPlane (α β γ : ℝ) (h : α * β ≠ 0)
  | cylinderCylinder (A C k δ a b : ℝ) (h : A * (k*b-δ*a) = 1)
  | sphereSphere (Q : Mat) (C : ℝ) (h : Q.transpose * Q = 1)
  | logCylinder (A M K E R₀ : ℝ) (hA : 0 < A) (hR : 0 < R₀) (h : A^2*M*E = 1)

def Family.source : Family → V → V
  | .affine .., t | .planeCylinder .., t => t
  | .sphereSphere .., t => spherical (t 0) (t 1) (t 2)
  | _, t => cyl (t 0) (t 1) (t 2)

def Family.current : Family → V → V
  | .affine L b _, t => L.mulVec t + b
  | .planeCylinder α β γ d _, t =>
    cyl (Real.sqrt (2*α*t 0+d)) (β*t 1) (t 2/(α*β)+γ*t 1)
  | .cylinderPlane α β γ _, t => ![α*(t 0)^2/2, β*t 1, t 2/(α*β)+γ*t 1]
  | .cylinderCylinder A C k δ a b _, t =>
    cyl (Real.sqrt (A*(t 0)^2+C)) (k*t 1+δ*t 2) (a*t 1+b*t 2)
  | .sphereSphere Q C _, t =>
    Q.mulVec (spherical ((Q.det*(t 0)^3+C) ^ (1/3 : ℝ)) (t 1) (t 2))
  | .logCylinder A M K E R₀ _ _ _, t =>
    cyl (A*t 0) (M*t 1+K*Real.log (t 0/R₀)) (E*t 2)

def Family.regular : Family → V → Prop
  | .affine .., _ => True
  | .planeCylinder α _ _ d _, t => 0 < 2*α*t 0+d
  | .cylinderCylinder A C .., t => 0 < t 0 ∧ 0 < A*(t 0)^2+C
  | .sphereSphere Q C _, t =>
    0 < t 0 ∧ 0 < Q.det*(t 0)^3+C ∧ Real.sin (t 1) ≠ 0
  | _, t => 0 < t 0

/-- Agreement in fixed frames on a dense regular chart in a connected open neighborhood.
The smooth local inverse in Chart supplies the Cartesian extension at its base. -/
def listed (c : Chart) : Prop :=
  ∃ (f : Family) (g h : Motion) (N T : Set V),
    IsOpen N ∧ c.base.coords ∈ N ∧ N ⊆ c.source ∧ IsConnected N ∧
    IsOpen T ∧ IsConnected T ∧ (∀ t ∈ T, f.regular t) ∧
    InjOn (fun t => g.act (f.source t)) T ∧
    (fun t => g.act (f.source t)) '' T ⊆ N ∧
    N ⊆ closure ((fun t => g.act (f.source t)) '' T) ∧
    ∀ t ∈ T, (c.place ⟨g.act (f.source t)⟩).coords = h.act (f.current t)

def affinePositive (c : Chart) : Prop :=
  ∃ (L : Mat) (b : V), 0 < L.det ∧
    near c.source c.base.coords fun x => (c.place ⟨x⟩).coords = L.mulVec x + b

def necessity : Prop := ∀ c : Chart, incompressible c → listed c
def sufficiency : Prop := ∀ c : Chart, listed c → incompressible c
def compressibleClassification : Prop := ∀ c : Chart, compressible c ↔ affinePositive c

end
end Ericksen.Local
