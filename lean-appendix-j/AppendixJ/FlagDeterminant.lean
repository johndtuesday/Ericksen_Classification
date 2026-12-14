import AppendixJ.FlagDescent

namespace Ericksen.AppendixJ
open Matrix
variable {K : Type*} [Field K] {O : Subring K} {a b : Fin 3 → K} {i j k : Fin 3}

/-- Coordinates in the order projected motion, scale motion, kernel. -/
def flagMatrix (a b : Fin 3 → K) (k : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![a,b,Pi.single k 1]

def flagColumns (z p v : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  (Matrix.of ![z,p,v])ᵀ

theorem flag_det_formula (z p v : Fin 3 → K)
    (pa : p ⬝ᵥ a = 0) (va : v ⬝ᵥ a = 0) (vb : v ⬝ᵥ b = 0) (k : Fin 3) :
    (flagMatrix a b k).det * (flagColumns z p v).det = (z ⬝ᵥ a) * (p ⬝ᵥ b) * v k := by
  have e (r s : Fin 3) : (flagMatrix a b k * flagColumns z p v) r s =
      ![z,p,v] s ⬝ᵥ ![a,b,Pi.single k 1] r := dotProduct_comm _ _
  rw [← det_mul,det_fin_three]
  simp [e,pa,va,vb,dotProduct_single_one]

theorem flag_columns_regular {z p v : Fin 3 → K}
    (rz : flagVector O z) (rp : flagVector O p) (rv : flagVector O v) :
    (flagColumns z p v).det ∈ O := by
  apply local_det_mem
  intro l n
  fin_cases n
  · exact rz l
  · exact rp l
  · exact rv l

theorem flag_matrix_unit (P : CurvePivot O a b i j k) :
    (flagMatrix a b k).det ≠ 0 ∧ (flagMatrix a b k).det ∈ O ∧
    (flagMatrix a b k).det⁻¹ ∈ O := by
  obtain ⟨L⟩ := pivot_local_flag P
  have e := flag_det_formula L.q L.p L.v L.proper.2.1 L.killing.2.1 L.killing.2.2.1 k
  rw [L.horizontal.2.1,L.proper.2.2.1,L.killing.2.2.2,mul_one,mul_one] at e
  refine ⟨left_ne_zero_of_mul_eq_one e,local_det_mem ?_,?_⟩
  · intro l n
    fin_cases l
    · exact P.row₁ n
    · exact P.row₂ n
    · change (Pi.single k 1 : Fin 3 → K) n ∈ O
      by_cases f : n = k <;> simp [Pi.single_apply,f,O.one_mem,O.zero_mem]
  · rw [inv_eq_of_mul_eq_one_right e]
    exact flag_columns_regular L.horizontal.1 L.proper.1 L.killing.1

variable {X : Type*} {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {h p v : Fin 3 → K} (C : ScaleFlag S A h)

theorem flag_det_scale (hp : A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1)
    (hv : A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0) (x : X) (z : Fin 3 → K) :
    (flagMatrix (flagRow C x) (localVertical S A h x) (C.k x)).det *
      (flagColumns z p v).det = (z ⬝ᵥ flagRow C x) * S.σ x * v (C.k x) := by
  have va := (C.plane x _).mpr hv
  have vb : v ⬝ᵥ localVertical S A h x = 0 := by rw [flag_weight x v hv,ev,mul_zero]
  unfold flagRow
  rw [flag_det_formula _ _ _ ((C.plane x _).mpr hp) va vb,flag_weight x p hp,ep,mul_one]

theorem kernel_slot_nonzero (hv : A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0)
    (nv : v ≠ 0) (x : X) : v (C.k x) ≠ 0 := by
  obtain ⟨e,f⟩ := (flag_line C x v).mpr ((spatial_rows_apply A h v).mpr ⟨hv,ev⟩)
  exact fun z => nv (pivot_kernel_coordinate (C.pivot x) e f z)

end Ericksen.AppendixJ
