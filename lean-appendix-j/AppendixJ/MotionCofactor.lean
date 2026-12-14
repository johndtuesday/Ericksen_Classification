import AppendixJ.FlagSystems

namespace Ericksen.AppendixJ
open Matrix
set_option maxHeartbeats 1100000
variable {K X : Type} [Field K] {m : ℕ} {S : ScaleAtlas K X m}
  {A : Matrix (Fin m) (Fin 3) K} {h p v : Fin 3 → K}

/-- The motion row in the determinant trivialization. -/
noncomputable def motionCofactor (p v : Fin 3 → K) (i : Fin 3) :=
  (flagColumns (Pi.single i 1) p v).det

theorem motionCofactor_pair (p v z : Fin 3 → K) :
    z ⬝ᵥ motionCofactor p v = (flagColumns z p v).det := by
  simp [dotProduct,Fin.sum_univ_three,motionCofactor,flagColumns,det_transpose,
    det_fin_three,Pi.single_apply]
  ring

theorem motionCofactor_kills (p v : Fin 3 → K) :
    v ⬝ᵥ motionCofactor p v = 0 ∧ p ⬝ᵥ motionCofactor p v = 0 := by
  rw [motionCofactor_pair,motionCofactor_pair]
  simp [flagColumns,det_transpose,det_fin_three]

variable (C : ScaleFlag S A h)
  (hp : A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0)
include C hp ep hv ev nv

theorem motionCofactor_survives (x : X) :
    (∃ i, motionCofactor p v i ≠ 0) ∧ ∃ q, q ⬝ᵥ motionCofactor p v = 1 := by
  obtain ⟨z,n,_⟩ := flag_section_exists C x hp ep hv ev nv
  rw [← motionCofactor_pair] at n
  constructor
  · by_contra! bad
    exact n (by rw [show motionCofactor p v = 0 from funext bad,dotProduct_zero])
  · exact ⟨(z ⬝ᵥ motionCofactor p v)⁻¹ • z,by
      rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ n]⟩

omit nv in
/-- A coordinate of the motion row times the inverse scale frame is
a regular linear combination of the kernel slots in the local ring. -/
theorem motionCofactor_local (y : X) (i : Fin 3) :
    ∃ u : Fin 3 → K, (∀ j, u j ∈ S.O y) ∧ v ⬝ᵥ u = (S.σ y)⁻¹ * motionCofactor p v i := by
  let t := (flagJacobian C y)⁻¹ * flagRow C y i
  have ht : t ∈ S.O y := (S.O y).mul_mem (flag_jacobian_unit C y).2.2 ((C.pivot y).row₁ i)
  refine ⟨Pi.single (C.k y) t,?_,?_⟩
  · intro j
    by_cases e : j = C.k y <;> simp [Pi.single_apply,e,ht,(S.O y).zero_mem]
  · have d := flag_det_scale C hp ep hv ev y (Pi.single i 1)
    rw [single_one_dotProduct] at d
    change flagJacobian C y * motionCofactor p v i = _ at d
    rw [dotProduct_single]
    unfold t
    have u := (flag_jacobian_unit C y).1
    have b := S.nz y
    field_simp
    linear_combination -d

end Ericksen.AppendixJ
