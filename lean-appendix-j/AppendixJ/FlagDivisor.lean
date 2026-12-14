import AppendixJ.FlagDeterminant

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] (D : CurveOrders K X)

/-- A local frame coefficient selected from finitely many rational
functions has finite divisor support. Individual functions may vanish
identically, provided they are never selected. -/
theorem selector_support {I : Type*} [Fintype I] (f : I → K) (l : X → I)
    (nz : ∀ x, f (l x) ≠ 0) :
    ∃ S : Finset X, ∀ x ∉ S, D.ord x (f (l x)) = 0 := by
  classical
  have aux (i : I) : ∃ S : Finset X, f i ≠ 0 → ∀ x ∉ S, D.ord x (f i) = 0 := by
    by_cases n : f i = 0
    · exact ⟨∅,fun ne => False.elim (ne n)⟩
    obtain ⟨S,s,_⟩ := D.principal (f i) n
    exact ⟨S,fun _ => s⟩
  choose S bound using aux
  refine ⟨Finset.univ.biUnion S,fun x hx => bound (l x) (nz x) x ?_⟩
  exact fun mem => hx (Finset.mem_biUnion.mpr ⟨l x,Finset.mem_univ _,mem⟩)

variable {D} {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {h p v : Fin 3 → K}

/-- A finite bracket trivialization, compatibility of the two local
rings, and the unit test in a discrete valuation ring. -/
structure ScalePlaces (D : CurveOrders K X) (S : ScaleAtlas K X m) : Prop where
  rings : ∀ x, S.O x = D.regular x
  brackets : ∃ (a : Fin 9 → K) (l : X → Fin 9), ∀ x, S.σ x = a (l x)
  unit : ∀ x, D.ord x (S.σ x) = 0 → (S.σ x)⁻¹ ∈ S.O x

theorem scale_support (loc : ScalePlaces D S) :
    ∃ T : Finset X, ∀ x ∉ T, D.ord x (S.σ x) = 0 := by
  obtain ⟨a,l,e⟩ := loc.brackets
  simpa only [← e] using selector_support D a l (fun x => (e x) ▸ S.nz x)

theorem scale_positive_degree (loc : ScalePlaces D S) (top : ScaleTop S) (dim : 0 < m)
    (T : Finset X) (out : ∀ x ∉ T, D.ord x (S.σ x) = 0) :
    0 < ∑ x ∈ T, D.ord x (S.σ x) := by
  have reg (x) : 0 ≤ D.ord x (S.σ x) :=
    D.good _ _ (S.nz x) ((loc.rings x) ▸ S.sectionReg x)
  apply Finset.sum_pos' (fun x _ => reg x)
  by_contra! zero
  have e (x) : D.ord x (S.σ x) = 0 := by
    by_cases hx : x ∈ T
    · exact le_antisymm (zero x hx) (reg x)
    · exact out x hx
  exact one_ne_zero (scale_negative_section S top dim 1 (fun x => by
    rw [mul_one]; exact loc.unit x (e x)))

omit [Algebra ℂ K] in
/-- The determinant with a fixed coefficient direction is nonzero in
the function field. Its projected coordinate is regular in every chart. -/
theorem flag_section_exists (C : ScaleFlag S A h) (x : X)
    (hp : A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0)
    (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0) :
    ∃ z : Fin 3 → K, (flagColumns z p v).det ≠ 0 ∧
      ∀ y, z ⬝ᵥ flagRow C y ≠ 0 ∧ z ⬝ᵥ flagRow C y ∈ S.O y := by
  have ex : ∃ t, flagRow C x t ≠ 0 := by
    by_contra! e
    have a := (C.pivot x).nz
    unfold flagRow at e
    simp [e] at a
  obtain ⟨t,e⟩ := ex
  let z := (Pi.single t 1 : Fin 3 → K)
  have nz : (flagColumns z p v).det ≠ 0 := by
    have eq := flag_det_scale C hp ep hv ev x z
    apply right_ne_zero_of_mul (a := (flagMatrix (flagRow C x) (localVertical S A h x) (C.k x)).det)
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (by simpa [z] using e) (S.nz x)) (kernel_slot_nonzero C hv ev nv x)
  refine ⟨z,nz,fun y => ⟨?_,?_⟩⟩
  · intro hy
    have eq := flag_det_scale C hp ep hv ev y z
    rw [hy,zero_mul,zero_mul] at eq
    exact (mul_ne_zero (flag_matrix_unit (C.pivot y)).1 nz) eq
  · simp only [z,single_dotProduct,one_mul]
    exact (C.pivot y).row₁ t

end Ericksen.AppendixJ
