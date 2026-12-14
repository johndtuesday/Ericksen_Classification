import AppendixJ.TangentCoordinates

set_option maxHeartbeats 1300000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {C : ConeDifferential Z B} {φ : P →+* K} {p : Fin 17} (T : TangentFrame C φ p)

/-- Extend the tangent frame on the slice by the Euler direction. -/
noncomputable def TangentFrame.extend : Matrix (Fin 17) (Option (Fin C.dim)) K :=
  fun n j => match j with
    | none => φ (eulerRows n)
    | some i => T.H n i

theorem TangentFrame.action (v : Option (Fin C.dim) → K) :
    T.extend *ᵥ v = v none • (fun n => φ (eulerRows n)) + T.H *ᵥ (v ∘ some) := by
  funext n
  simp only [mulVec,dotProduct,Fintype.sum_option,TangentFrame.extend,Pi.add_apply,
    Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (v none)]

theorem TangentFrame.injective : Function.Injective T.extend.mulVec := by
  intro v w h
  rw [T.action,T.action] at h
  have pivot := congrFun h p
  simp only [Pi.add_apply,T.mul_pivot,Pi.smul_apply,smul_eq_mul,T.point.euler,
    mul_one,add_zero] at pivot
  rw [pivot] at h
  funext i
  cases i with
  | none => exact pivot
  | some j =>
    have a := congrFun (add_left_cancel h) (T.s j)
    rw [T.mul_axis,T.mul_axis] at a
    exact a

theorem TangentFrame.spatial :
    B.map φ = T.extend * spatialRows T.A (verticalRow B φ p) := by
  ext i j
  have h := T.action ((spatialRows T.A (verticalRow B φ p)).col j)
  change T.extend *ᵥ _ = verticalRow B φ p j • (fun n => φ (eulerRows n)) +
    T.H *ᵥ T.A.col j at h
  rw [T.decompose,add_sub_cancel] at h
  exact congrFun h.symm i

theorem TangentFrame.scale :
    (fun n => φ (eulerRows n)) = T.extend *ᵥ scaleEuler C.dim K := by
  rw [T.action]
  change _ = (1 : K) • _ + T.H *ᵥ 0
  rw [one_smul,mulVec_zero,add_zero]

/-- Both the generic and closed immersion in the scale argument can be
constructed by the same procedure over the corresponding residue field. -/
noncomputable def TangentFrame.immersion :
    ChartImmersion Z B φ T.A (verticalRow B φ p) :=
  ⟨T.point.hit,T.point.off,T.extend,T.injective,T.spatial,T.scale⟩

theorem slice_immersion (C : ConeDifferential Z B) (x : OnSlice Z φ p) :
    ∃ s : Fin C.dim → Fin 17, SeparatesSlice (C.jac φ) p s ∧
      Nonempty (ChartImmersion Z B φ ((horizontalRows B p s).map φ) (verticalRow B φ p)) := by
  obtain ⟨U⟩ := tangent_frame_exists C x
  exact ⟨U.s,U.sep,⟨U.immersion⟩⟩

end Ericksen.AppendixJ
