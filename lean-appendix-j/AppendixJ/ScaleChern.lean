import AppendixJ.ScaleConnection

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] {m : ℕ}

/-- Local rings in a common function field, a rational scale, and the
changes of cotangent frame. The local tangent column of z is Mₓ z.
The scale coefficient σₓ compares one rational section with a local
frame. The row gₓ is d log σₓ in the rational cotangent frame. -/
structure ScaleAtlas (K X : Type*) [Field K] (m : ℕ) where
  O : X → Subring K
  σ : X → K
  nz : ∀ x, σ x ≠ 0
  sectionReg : ∀ x, σ x ∈ O x
  M : X → Matrix (Fin m) (Fin m) K
  basis : ∀ x, IsUnit (M x)
  g : X → Fin m → K
  logUnit : ∀ x, (σ x)⁻¹ ∈ O x → ∃ b : Fin m → K, (∀ i, b i ∈ O x) ∧ b ᵥ* M x = g x
  global : ∀ a : K, a ≠ 0 → (∀ x, a ∈ O x) → ∀ x, a⁻¹ ∈ O x

variable (S : ScaleAtlas K X m)

/-- The difference of two rows is a logarithmic transition differential
plus a Čech coboundary. -/
def scaleForm (b : X → Fin m → K) (x : X) : Fin m → K :=
  S.g x + b x ᵥ* S.M x

def scaleCup (b : X → Fin m → K) (x : Fin (m+1) → X) :
    Matrix (Fin m) (Fin m) K := fun i =>
  scaleForm S b (x i.succ) - scaleForm S b (x i.castSucc)

/-- Geometric input from the nonzero top Chern number of L. On every
choice of regular local corrections the top logarithmic cup product
has a nonzero representative on some intersection. This formulation
uses generic differentials and does not assert a comparison theorem. -/
def ScaleTop : Prop :=
  ∀ b, (∀ x i, b x i ∈ S.O x) → ∃ x, (scaleCup S b x).det ≠ 0

/-- A tangent vector on which all local forms agree lies in the
kernel of every matrix representing the top cup product. -/
theorem scale_cup_kernel (b : X → Fin m → K) (x : Fin (m+1) → X)
    (z : Fin m → K) (a : K) (same : ∀ y, scaleForm S b y ⬝ᵥ z = a) :
    scaleCup S b x *ᵥ z = 0 := by
  funext i
  change (scaleForm S b _ - scaleForm S b _) ⬝ᵥ z = 0
  rw [sub_dotProduct,same,same,sub_self]

theorem scale_top_separates (top : ScaleTop S) (b : X → Fin m → K)
    (reg : ∀ x i, b x i ∈ S.O x) (z : Fin m → K) (a : K)
    (same : ∀ y, scaleForm S b y ⬝ᵥ z = a) : z = 0 := by
  obtain ⟨x,nz⟩ := top b reg
  by_contra ne
  exact nz (exists_mulVec_eq_zero_iff.mp ⟨z,ne,scale_cup_kernel S b x z a same⟩)

/-- A nonzero coefficient of weight −1 would make the chosen scale
section invertible in every stalk. Its logarithmic derivative could
then be canceled everywhere, even on a positive-dimensional base. -/
theorem scale_negative_section (top : ScaleTop S) (dim : 0 < m) (u : K)
    (reg : ∀ x, (S.σ x)⁻¹ * u ∈ S.O x) : u = 0 := by
  by_contra nu
  have ur (x) : u ∈ S.O x := by
    simpa [S.nz x] using (S.O x).mul_mem (S.sectionReg x) (reg x)
  have sr (x) : (S.σ x)⁻¹ ∈ S.O x := by
    simpa [mul_assoc,nu] using (S.O x).mul_mem (reg x) (S.global u nu ur x)
  choose b rb eb using fun x => S.logUnit x (sr x)
  let z : Fin m → K := fun _ => 1
  have e := scale_top_separates S top (fun x => -b x)
    (fun x i => (S.O x).neg_mem (rb x i)) z 0 (by
      intro x
      simp [scaleForm,neg_vecMul,eb])
  exact one_ne_zero (congrFun e ⟨0,dim⟩)

end Ericksen.AppendixJ
