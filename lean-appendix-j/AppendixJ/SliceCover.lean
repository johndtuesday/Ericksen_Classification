import AppendixJ.TransitionColumns
import AppendixJ.ScaleFamily

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {C : ConeDifferential Z B}

/-- Scalar geometric inputs. A rational normalized point, regular
normalized points in local rings with residue maps, their relation by
scaling, and the global unit property. There are no tangent frames here. -/
structure SliceCover (K Y : Type*) [Field K] [Algebra ℂ K] (Z : Ideal P) where
  φ : P →ₐ[ℂ] K
  p : Fin 17
  point : OnSlice Z φ.toRingHom p
  O : Y → Subring K
  q : Y → Fin 17
  U : ∀ y, RegularSlice Z (O y) (q y)
  σ : Y → K
  nz : ∀ y, σ y ≠ 0
  scaled : ∀ y, (U y).generic =
    (aeval (R := ℂ) (fun n => σ y ^ cylinderWeight n * φ (X n))).toRingHom
  global : ∀ a : K, a ≠ 0 → (∀ y, a ∈ O y) → ∀ y, a⁻¹ ∈ O y

variable (D : SliceCover K Y Z)

/-- Compatible generic and local tangent bases chosen from coordinate
readings, with a common dimension established by the Jacobian rank. -/
structure SliceFrames (C : ConeDifferential Z B) (D : SliceCover K Y Z) where
  T : TangentFrame C D.φ.toRingHom D.p
  U : ∀ y, TangentFrame C (D.U y).generic (D.q y)
  V : ∀ y, TangentFrame C (eval (D.U y).x) (D.q y)
  same : ∀ y, (U y).s = (V y).s
  reg : ∀ y i j, (U y).H i j ∈ D.O y
  change : ∀ y, WeightedChange C D.φ.toRingHom (D.U y).generic (D.σ y)

theorem slice_frames_exist (C : ConeDifferential Z B)
    (change : ∀ y, WeightedChange C D.φ.toRingHom (D.U y).generic (D.σ y)) :
    Nonempty (SliceFrames C D) := by
  obtain ⟨T⟩ := tangent_frame_exists C D.point
  choose U V h using fun y => regular_tangent_frames (D.U y) C
  exact ⟨⟨T,U,V,fun y => (h y).1,fun y => (h y).2,change⟩⟩

variable {D} (F : SliceFrames C D)

include F in
theorem SliceFrames.regular_brackets (y : Y) (n : Fin 17) (hn : n.val < 9) :
    D.σ y * D.φ (X n) ∈ D.O y :=
  shift_bracket_regular (F.change y) (fun i => ((D.U y).ψ (X i)).property) hn

/-- Construct the scale atlas, including its logarithmic unit condition. -/
noncomputable def SliceFrames.atlas : ScaleAtlas K Y C.dim where
  O := D.O
  σ := D.σ
  nz := D.nz
  sectionReg y := shift_scale_regular F.T (F.change y) (fun n => ((D.U y).ψ (X n)).property)
  M y := shiftMatrix F.T (F.U y) (D.σ y)
  basis y := shiftMatrix_unit F.T (F.U y) (F.change y)
  g y := shiftRow (q := D.q y) F.T (D.σ y)
  logUnit y := shiftMatrix_log F.T (F.U y) (F.change y) (F.reg y)
  global := D.global

theorem SliceFrames.local_horizontal (y : Y) :
    (F.U y).A = localProjected F.atlas F.T.A y :=
  shift_horizontal F.T (F.U y) (F.change y)

theorem SliceFrames.local_vertical (y : Y) :
    verticalRow B (D.U y).generic (D.q y) =
      localVertical F.atlas F.T.A (verticalRow B D.φ.toRingHom D.p) y :=
  shift_vertical F.T (F.U y) (F.change y)

/-- Evaluate the polynomial formulas in the local ring itself. Both
the generic transition and the closed immersion follow by base change. -/
noncomputable def SliceFrames.fiber (y : Y) :
    ScaleFiber F.atlas F.T.A (verticalRow B D.φ.toRingHom D.p) Z B y := by
  let U := D.U y
  let L := (horizontalRows B (D.q y) (F.U y).s).map U.ψ
  let b := fun j => U.ψ (B (D.q y) j)
  refine ⟨U.ρ,U.units,L,b,F.local_horizontal y,F.local_vertical y,U.x,?_⟩
  have hor : L.map U.ρ = (F.V y).A := by
    change (horizontalRows B (D.q y) (F.U y).s).map (U.ρ.comp U.ψ) = _
    rw [U.residue,F.same]
    rfl
  have ver : U.ρ ∘ b = verticalRow B (eval (D.U y).x) (D.q y) :=
    funext fun i => DFunLike.congr_fun U.residue (B (D.q y) i)
  change ChartImmersion Z B (eval U.x) (L.map U.ρ) (U.ρ ∘ b)
  rw [hor,ver]
  exact (F.V y).immersion

end Ericksen.AppendixJ
