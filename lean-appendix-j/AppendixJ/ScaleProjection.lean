import AppendixJ.ScaleChern

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] {m : ℕ}

def spatialRows (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) :
    Matrix (Option (Fin m)) (Fin 3) K
  | none => h
  | some i => A i

theorem spatial_rows_apply (A : Matrix (Fin m) (Fin 3) K) (h v : Fin 3 → K) :
    spatialRows A h *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 := by
  exact ⟨fun e => ⟨funext fun i => congrFun e (some i),congrFun e none⟩,
    fun e => funext fun i => by cases i with
      | none => exact e.2
      | some i => exact congrFun e.1 i⟩

variable (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K)

/-- In a local scale frame both the projected field and the derivative
of log scale have weight one. -/
def localProjected (x : X) := S.σ x • (S.M x * A)

def localVertical (x : X) := S.σ x • (h - S.g x ᵥ* A)

theorem projected_action (x : X) (v : Fin 3 → K) :
    localProjected S A x *ᵥ v = S.σ x • (S.M x *ᵥ (A *ᵥ v)) := by
  rw [localProjected,smul_mulVec_assoc,mulVec_mulVec]

theorem vertical_action (x : X) (v : Fin 3 → K) :
    localVertical S A h x ⬝ᵥ v = S.σ x * (h ⬝ᵥ v - S.g x ⬝ᵥ (A *ᵥ v)) := by
  rw [localVertical,smul_dotProduct,sub_dotProduct,dotProduct_mulVec,smul_eq_mul]

theorem projection_kernel_invariant (x : X) (v : Fin 3 → K) :
    localProjected S A x *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  rw [projected_action,smul_eq_zero,or_iff_right (S.nz x)]
  exact ⟨fun e => mulVec_injective_of_isUnit (S.basis x) (e.trans (mulVec_zero _).symm),
    fun e => by rw [e,mulVec_zero]⟩

/-- Local data from constant ranks of the spatial and augmented
matrices. Full spatial rank uses all three columns. -/
structure ScaleRanks : Prop where
  vertical : ∀ x i, localVertical S A h x i ∈ S.O x
  projected : ∀ x, let B := localProjected S A x
                   ∃ r c, ScalePivot (n := B.rank) (S.O x) (B.submatrix r c)
  full : (spatialRows A h).rank = 3 → ∀ x, ∃ r : Fin 3 → Option (Fin m),
    ScalePivot (S.O x) ((spatialRows (localProjected S A x)
      (localVertical S A h x)).submatrix r id)

/-- If there is no Euler lift, the vertical component factors through
the projected fields. -/
theorem transverse_annihilation
    (no : ¬∃ v, A *ᵥ v = 0 ∧ h ⬝ᵥ v = 1) (v : Fin 3 → K)
    (z : A *ᵥ v = 0) : h ⬝ᵥ v = 0 := by
  by_contra nz
  exact no ⟨(h ⬝ᵥ v)⁻¹ • v,by rw [mulVec_smul,z,smul_zero],
    by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ nz]⟩

theorem transverse_forms (rk : ScaleRanks S A h)
    (no : ¬∃ v, A *ᵥ v = 0 ∧ h ⬝ᵥ v = 1) :
    ∃ b : X → Fin m → K, (∀ x i, b x i ∈ S.O x) ∧
      ∀ v x, scaleForm S b x ⬝ᵥ (A *ᵥ v) = h ⬝ᵥ v := by
  have cov (x : X) : ∃ b : Fin m → K, (∀ i, b i ∈ S.O x) ∧
      ∀ v, b ⬝ᵥ (localProjected S A x *ᵥ v) = localVertical S A h x ⬝ᵥ v := by
    obtain ⟨r,c,P⟩ := rk.projected x
    exact regular_partial_connection _ _ (rk.vertical x) r c le_rfl P (by
      intro v z
      have hz := (projection_kernel_invariant S A x v).mp z
      rw [vertical_action,transverse_annihilation A h no v hz,hz,dotProduct_zero,sub_self,mul_zero])
  choose b reg act using cov
  refine ⟨b,reg,?_⟩
  intro v x
  have a := act x v
  rw [projected_action,dotProduct_smul,smul_eq_mul,vertical_action] at a
  rw [scaleForm,add_dotProduct,← dotProduct_mulVec,mul_left_cancel₀ (S.nz x) a]
  ring

/-- The top cup test forces an Euler lift for positive spatial rank. -/
theorem scale_lift (top : ScaleTop S) (rk : ScaleRanks S A h)
    (positive : 0 < (spatialRows A h).rank) :
     ∃ v, A *ᵥ v = 0 ∧ h ⬝ᵥ v = 1 := by
  by_contra no
  obtain ⟨b,reg,same⟩ := transverse_forms S A h rk no
  have z (v) := scale_top_separates S top b reg _ _ (same v)
  have e : spatialRows A h = 0 := by
    ext i j
    have w := (spatial_rows_apply A h (Pi.single j 1)).mpr
      ⟨z _,transverse_annihilation A h no _ (z _)⟩
    rw [mulVec_single_one] at w
    exact congrFun w i
  rw [e,rank_zero] at positive
  exact (lt_irrefl _ positive)

end Ericksen.AppendixJ
