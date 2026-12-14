import AppendixJ.FlagCoordinates

namespace Ericksen.AppendixJ
variable {K : Type*} [Field K] {O : Subring K} {a b : Fin 3 → K} {i j k : Fin 3}

theorem flag_dot_regular {z : Fin 3 → K} (hz : flagVector O z) (ha : flagVector O a) :
    z ⬝ᵥ a ∈ O := O.sum_mem (fun i _ => O.mul_mem (hz i) (ha i))

theorem flag_regular_coordinates (P : CurvePivot O a b i j k) (L : LocalFlag O a b k)
    (z : Fin 3 → K) :
    flagVector O z ↔ z ⬝ᵥ a ∈ O ∧ z ⬝ᵥ b ∈ O ∧ z k ∈ O := by
  constructor
  · intro h
    exact ⟨flag_dot_regular h P.row₁,flag_dot_regular h P.row₂,h k⟩
  · rintro ⟨ha,hb,hk⟩ n
    have e := congrFun (flag_decomposition P L z) n
    rw [e]
    exact O.add_mem (O.add_mem (O.mul_mem ha (L.horizontal.1 n)) (O.mul_mem hb (L.proper.1 n)))
      (O.mul_mem hk (L.killing.1 n))

theorem flag_projected_kernel (P : CurvePivot O a b i j k) (L : LocalFlag O a b k)
    (z : Fin 3 → K) (reg : flagVector O z) :
    z ⬝ᵥ a = 0 ↔ ∃ u t : K, u ∈ O ∧ t ∈ O ∧ z = u • L.p + t • L.v := by
  constructor
  · intro za
    exact ⟨_,_,flag_dot_regular reg P.row₂,reg k,by
      simpa only [za,zero_smul,zero_add] using flag_decomposition P L z⟩
  · rintro ⟨u,t,_,_,rfl⟩
    simp [add_dotProduct,smul_dotProduct,L.proper.2.1,L.killing.2.1]

theorem flag_killing_kernel (P : CurvePivot O a b i j k) (L : LocalFlag O a b k)
    (z : Fin 3 → K) (reg : flagVector O z) (za : z ⬝ᵥ a = 0) :
    z ⬝ᵥ b = 0 ↔ ∃ t : K, t ∈ O ∧ z = t • L.v := by
  constructor
  · intro zb
    exact ⟨_,reg k,by simpa only [za,zb,zero_smul,zero_add] using flag_decomposition P L z⟩
  · rintro ⟨t,_,rfl⟩
    simp [smul_dotProduct,L.killing.2.2.1]

theorem flag_surjections (P : CurvePivot O a b i j k) (u : K) (reg : u ∈ O) :
    (∃ z, flagVector O z ∧ z ⬝ᵥ a = u) ∧
    (∃ z, flagVector O z ∧ z ⬝ᵥ a = 0 ∧ z ⬝ᵥ b = u) := by
  obtain ⟨z,h,e,_⟩ := pivot_coordinates P reg O.zero_mem O.zero_mem
  obtain ⟨w,f,n,m,_⟩ := pivot_coordinates P O.zero_mem reg O.zero_mem
  exact ⟨⟨z,h,e⟩,⟨w,f,n,m⟩⟩

/-- The two lines and the plane do not depend on the horizontal
coordinate or the choice of scale frame. -/
theorem flag_overlap (a b z : Fin 3 → K) {r s : K} (c : K) (nr : r ≠ 0) (ns : s ≠ 0) :
    (z ⬝ᵥ (r • a) = 0 ↔ z ⬝ᵥ a = 0) ∧
    (z ⬝ᵥ a = 0 → z ⬝ᵥ (s • b + c • a) = s * (z ⬝ᵥ b)) ∧
    (z ⬝ᵥ a = 0 → (z ⬝ᵥ (s • b + c • a) = 0 ↔ z ⬝ᵥ b = 0)) := by
  simp [dotProduct_smul,dotProduct_add,nr,ns]
  constructor <;> intro h <;> simp [h,ns]

end Ericksen.AppendixJ
