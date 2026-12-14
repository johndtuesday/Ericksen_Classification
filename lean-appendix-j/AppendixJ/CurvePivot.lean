import AppendixJ.CurveFrame

namespace Ericksen.AppendixJ

variable {K : Type*} [Field K] {a b v p : Fin 3 → K} {s : K}

/-- Two rows evaluated in a local frame. A unit minor in columns i,j
permits division in the local ring. Its omitted column is k. -/
structure CurvePivot (O : Subring K) (a b : Fin 3 → K) (i j k : Fin 3) : Prop where
  cover : ∀ n, n = i ∨ n = j ∨ n = k
  distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k
  row₁ : ∀ n, a n ∈ O
  row₂ : ∀ n, b n ∈ O
  nz : a i*b j-a j*b i ≠ 0
  unit : (a i*b j-a j*b i)⁻¹ ∈ O

variable {O : Subring K} {i j k : Fin 3}

theorem pivot_sum (P : CurvePivot O a b i j k) (z : Fin 3 → K) :
    ∑ n, z n = z i + z j + z k := by
  classical
  have eq : Finset.univ = ({i,j,k} : Finset (Fin 3)) := by
    ext n
    simp [P.cover n]
  rw [eq]
  obtain ⟨x,y,w⟩ := P.distinct
  simp [x,y,w,add_assoc]

theorem pivot_kernel_coordinate (P : CurvePivot O a b i j k)
    (ha : v ⬝ᵥ a = 0) (hb : v ⬝ᵥ b = 0) (hz : v k = 0) : v = 0 := by
  rw [dotProduct,pivot_sum P,hz,zero_mul,add_zero] at ha hb
  have x := (mul_eq_zero.mp (show (a i*b j-a j*b i)*v i = 0 by
    linear_combination b j*ha-a j*hb)).resolve_left P.nz
  have y := (mul_eq_zero.mp (show (a i*b j-a j*b i)*v j = 0 by
    linear_combination a i*hb-b i*ha)).resolve_left P.nz
  funext n
  rcases P.cover n with rfl|rfl|rfl
  · exact x
  · exact y
  · exact hz

/-- Adjust the chosen proper lift along the Killing line so its
omitted coordinate is zero. Cramer's rule supplies two regular entries. -/
theorem pivot_regular_lift (P : CurvePivot O a b i j k)
    (ha : v ⬝ᵥ a = 0) (hb : v ⬝ᵥ b = 0) (nv : v ≠ 0)
    (pa : p ⬝ᵥ a = 0) (pb : p ⬝ᵥ b = s) (ns : s ≠ 0) :
    ∃ t : K, ∀ n, s⁻¹ * (p+t • v) n ∈ O := by
  have vk : v k ≠ 0 := fun z => nv (pivot_kernel_coordinate P ha hb z)
  let t := -(p k / v k)
  let q := p + t • v
  have qk : q k = 0 := by simp [q,t,vk]
  have h : q ⬝ᵥ a = 0 := by simp [q,add_dotProduct,smul_dotProduct,pa,ha]
  have g : q ⬝ᵥ b = s := by simp [q,add_dotProduct,smul_dotProduct,pb,hb]
  rw [dotProduct,pivot_sum P,qk,zero_mul,add_zero] at h g
  let Δ := a i*b j-a j*b i
  have nz : Δ ≠ 0 := P.nz
  have x : s⁻¹ * q i = Δ⁻¹ * (-a j) := by
    field_simp [ns,nz]
    dsimp [Δ]
    linear_combination b j*h-a j*g
  have y : s⁻¹ * q j = Δ⁻¹ * a i := by
    field_simp [ns,nz]
    dsimp [Δ]
    linear_combination a i*g-b i*h
  refine ⟨t,?_⟩
  intro n
  change s⁻¹ * q n ∈ O
  rcases P.cover n with rfl|rfl|rfl
  · rw [x]
    exact O.mul_mem P.unit (O.neg_mem (P.row₁ _))
  · rw [y]
    exact O.mul_mem P.unit (P.row₁ _)
  · rw [qk,mul_zero]
    exact O.zero_mem

end Ericksen.AppendixJ
