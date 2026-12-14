import AppendixJ.ScaleDifferentials
import AppendixJ.ProjectionDirections
import AppendixJ.LowDimensionTrace

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 270000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}

section
variable {D : SliceCover K Y Z} (F : SliceFrames A D) (Δ : Fin A.dim → Derivation ℂ K K)
  (act : ∀ j n, Δ j (D.φ (X n)) = F.T.H n j)
include act

theorem SliceFrames.dual_coordinates (i j : Fin A.dim) :
    Δ j (D.φ (X (F.T.s i))) = (Pi.single i 1 : Fin A.dim → K) j := by
  rw [act,F.T.dual]
  simp [Pi.single_apply,eq_comm]

theorem SliceFrames.section_log (y : Y) : F.atlas.g y = scaleLog Δ (D.σ y) := by
  funext i
  have a := (F.change y).readings (D.q y)
  rw [show (D.U y).generic (X (D.q y)) = 1 from (D.U y).point.one,
    (D.U y).point.weight,pow_one] at a
  change 1 = D.σ y * D.φ (X (D.q y)) at a
  have z := congrArg (Δ i) a
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,act] at z
  have b : D.φ (X (D.q y)) = (D.σ y)⁻¹ := (inv_eq_of_mul_eq_one_right a.symm).symm
  change -D.σ y * F.T.H (D.q y) i = Δ i (D.σ y) / D.σ y
  rw [neg_mul,div_eq_inv_mul,← b]
  exact neg_eq_of_add_eq_zero_right z.symm

theorem SliceFrames.reading_derivative (y : Y) (n : Fin 17) (i : Fin A.dim) :
    Δ i ((D.U y).generic (X n)) = D.σ y ^ cylinderWeight n *
      (F.T.H n i + D.φ (eulerRows n) * F.atlas.g y i) := by
  rw [(F.change y).readings,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    log_power_rule _ _ (D.nz y),F.section_log Δ act]
  have E : D.φ (eulerRows n) = (cylinderWeight n : K) * D.φ (X n) := by
    rw [eulerRows,map_mul,show D.φ (MvPolynomial.C (cylinderWeight n : ℂ)) =
      algebraMap ℂ K (cylinderWeight n : ℂ) from D.φ.commutes _,map_natCast]
  rw [E]
  change _ * Δ i (D.φ (X n)) + D.φ (X n) * _ =
    _ * (_ + _ * (Δ i (D.σ y) / D.σ y))
  rw [act]
  ring

theorem SliceFrames.coordinate_row (y : Y) (j : Fin A.dim) :
    F.atlas.M y j = differentialRow Δ ((D.U y).generic (X ((F.U y).s j))) := by
  funext i
  exact (F.reading_derivative Δ act y _ i).symm

theorem SliceFrames.local_gradient (y : Y) (n : Fin 17) :
    differentialRow Δ ((D.U y).generic (X n)) = (F.U y).H n ᵥ* F.atlas.M y := by
  funext i
  have e := congrFun (shiftMatrix_lift F.T (F.U y) (F.change y) (Pi.single i 1)) n
  rw [shiftVector,mulVec_single_one,mulVec_single_one,dotProduct_single_one] at e
  exact (F.reading_derivative Δ act y n i).trans e.symm

end

/-- Reading a derivative in one local cotangent direction is itself a
derivation. The inverse transition matrix gives its coefficients. -/
noncomputable def frameDerivativeAt {m : ℕ} (S : ScaleAtlas K Y m)
    (Δ : Fin m → Derivation ℂ K K) (y : Y) (i : Fin m) : Derivation ℂ K K :=
  ∑ j, (S.M y)⁻¹ j i • Δ j

theorem frameDerivativeAt_apply {m : ℕ} (S : ScaleAtlas K Y m)
    (Δ : Fin m → Derivation ℂ K K) (y : Y) (i : Fin m) (x : K) :
    frameDerivativeAt S Δ y i x = (differentialRow Δ x ᵥ* (S.M y)⁻¹) i := by
  rw [frameDerivativeAt,direction_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable {G : GenericSlice K Z} {unit : G.globalUnits}
  (F : SliceFrames A (G.cover unit)) (Δ : Fin A.dim → Derivation ℂ K K)
  (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
include act

theorem SliceFrames.derivative_regular (y : ProjectiveReading Z) (a : K) (ha : a ∈ F.atlas.O y) :
    FrameRegular F.atlas y (differentialRow Δ a) := by
  intro i
  rw [← frameDerivativeAt_apply]
  apply G.derivative_preserves_ring y.slice _ _ ⟨a,ha⟩
  intro n
  change frameDerivativeAt F.atlas Δ y i (((G.cover unit).U y).generic (X n)) ∈ F.atlas.O y
  rw [frameDerivativeAt_apply,F.local_gradient Δ act,vecMul_vecMul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (F.atlas.basis y)),vecMul_one]
  exact F.reg y n i

theorem SliceFrames.differentials : DifferentialAtlas F.atlas Δ := by
  refine ⟨F.section_log Δ act,fun y i => ?_,F.derivative_regular Δ act⟩
  exact ⟨_,(((G.cover unit).U y).ψ (X ((F.U y).s i))).property,F.coordinate_row Δ act y i⟩

end Ericksen.AppendixJ
