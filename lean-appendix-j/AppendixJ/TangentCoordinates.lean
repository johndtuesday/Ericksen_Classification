import AppendixJ.ConeDifferential
import AppendixJ.TangentAxes

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial Module
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
variable {m : ℕ} {φ : P →+* K} {p : Fin 17}

/-- A point of the family in a normalized weight-one bracket chart. -/
structure OnSlice (Z : Ideal P) (φ : P →+* K) (p : Fin 17) : Prop where
  hit : Z ≤ RingHom.ker φ
  weight : cylinderWeight p = 1
  one : φ (X p) = 1

theorem OnSlice.off (x : OnSlice Z φ p) : ∃ i, φ (X i) ≠ 0 := ⟨p,x.one ▸ one_ne_zero⟩

theorem OnSlice.euler (x : OnSlice Z φ p) : φ (eulerRows p) = 1 := by
  simp [eulerRows,x.weight,x.one]

def ConeDifferential.dim (C : ConeDifferential Z B) := 16 - C.rank

theorem slice_dimension (C : ConeDifferential Z B) (x : OnSlice Z φ p) :
    finrank K (LinearMap.ker (tangentPivot (C.jac φ) p)) = C.dim := by
  have h := tangent_count _ p _ (C.euler_tangent φ x.hit) x.euler
  rw [C.field_rank φ x.hit x.off,Fintype.card_fin] at h
  unfold ConeDifferential.dim
  omega

/-- A tangent basis dual to a selection of coordinate readings on the slice. -/
structure TangentFrame (C : ConeDifferential Z B) (φ : P →+* K) (p : Fin 17) where
  point : OnSlice Z φ p
  s : Fin C.dim → Fin 17
  sep : SeparatesSlice (C.jac φ) p s
  H : Matrix (Fin 17) (Fin C.dim) K
  tan : ∀ j, C.jac φ *ᵥ H.col j = 0
  pivot : ∀ j, H p j = 0
  dual : ∀ i j, H (s i) j = (Pi.single j 1 : Fin C.dim → K) i

theorem tangent_frame_exists (C : ConeDifferential Z B) (x : OnSlice Z φ p) :
    Nonempty (TangentFrame C φ p) := by
  have dim := slice_dimension C x
  obtain ⟨s,sep⟩ := slice_axes_exist _ _ dim
  obtain ⟨H,h,piv,d⟩ := slice_lifts dim sep
  exact ⟨⟨x,s,sep,H,h,piv,d⟩⟩

variable {C : ConeDifferential Z B} (T : TangentFrame C φ p)

theorem TangentFrame.mul_tangent (v : Fin C.dim → K) :
    C.jac φ *ᵥ (T.H *ᵥ v) = 0 := by
  have h : C.jac φ * T.H = 0 := by
    ext i j
    exact congrFun (T.tan j) i
  rw [mulVec_mulVec,h,zero_mulVec]

theorem TangentFrame.mul_pivot (v : Fin C.dim → K) : (T.H *ᵥ v) p = 0 := by
  simp [mulVec,dotProduct,T.pivot]

theorem TangentFrame.mul_axis (v : Fin C.dim → K) (i : Fin C.dim) :
    (T.H *ᵥ v) (T.s i) = v i := by
  simp [mulVec,dotProduct,T.dual,Pi.single_apply]

theorem TangentFrame.recover {u : Fin 17 → K} (tan : C.jac φ *ᵥ u = 0) (piv : u p = 0) :
    T.H *ᵥ (u ∘ T.s) = u := by
  apply sub_eq_zero.mp
  apply T.sep
  · rw [mulVec_sub,T.mul_tangent,tan,sub_self]
  · rw [Pi.sub_apply,T.mul_pivot,piv,sub_self]
  · intro i
    rw [Pi.sub_apply,T.mul_axis,Function.comp_apply,sub_self]

/-- The vertical coefficient is the derivative of the normalized
bracket. Remove its Euler multiple before reading the slice coordinates. -/
noncomputable def horizontalRows (B : Matrix (Fin 17) (Fin 3) P) (p : Fin 17)
    (s : Fin m → Fin 17) : Matrix (Fin m) (Fin 3) P :=
  fun i j => B (s i) j - eulerRows (s i) * B p j

noncomputable def TangentFrame.A := (horizontalRows B p T.s).map φ

noncomputable def verticalRow (B : Matrix (Fin 17) (Fin 3) P) (φ : P →+* K) (p : Fin 17) :=
  fun j => φ (B p j)

theorem TangentFrame.decompose (j : Fin 3) :
    T.H *ᵥ T.A.col j = (B.map φ).col j - verticalRow B φ p j • (fun n => φ (eulerRows n)) := by
  let v := (B.map φ).col j - verticalRow B φ p j • (fun n => φ (eulerRows n))
  have tan : C.jac φ *ᵥ v = 0 := by
    dsimp only [v]
    rw [mulVec_sub,mulVec_smul,C.spatial_tangent φ T.point.hit,
      C.euler_tangent φ T.point.hit,smul_zero,sub_self]
  have piv : v p = 0 := by simp [v,Matrix.col,verticalRow,T.point.euler]
  have col : T.A.col j = v ∘ T.s := by
    funext i
    simp [TangentFrame.A,horizontalRows,v,Matrix.col,verticalRow,mul_comm]
  rw [col]
  exact T.recover tan piv

end Ericksen.AppendixJ
