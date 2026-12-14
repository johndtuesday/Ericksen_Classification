import AppendixJ.TangentImmersion
import AppendixJ.ScaleFiberPivot

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K I : Type*} [Field K] {O : Subring K} {ρ : O →+* ℂ} {m n : ℕ}

/-- A full column rank test over the residue field gives both uniqueness
over the function field and regularity of solutions with regular values. -/
theorem regular_full_columns [Fintype I] (A : Matrix I (Fin n) O)
    (units : DetectsUnits ρ) (inj : Function.Injective (A.map ρ).mulVec) :
    Function.Injective (A.map O.subtype).mulVec ∧
      ∀ v, (∀ i, ((A.map O.subtype) *ᵥ v) i ∈ O) → ∀ i, v i ∈ O := by
  have rank := (full_columns _).mpr inj
  rw [Fintype.card_fin] at rank
  obtain ⟨r,h⟩ := select_rank_rows (A.map ρ)
  let u := r ∘ finCongr rank.symm
  have li : LinearIndependent ℂ (((A.map ρ).submatrix u id).row) :=
    h.comp _ (finCongr rank.symm).injective
  have nz := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_rows_iff_isUnit.mp li))
  have pivot : ScalePivot O ((A.map O.subtype).submatrix u id) :=
    pivot_of_residue units (A.submatrix u id) nz
  have inv := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr pivot.nz)
  exact ⟨fun _ _ e => mulVec_injective_of_isUnit inv (funext fun i => congrFun e (u i)),
    fun v reg => pivot_solution_regular pivot v (fun i => reg (u i))⟩

/-- Append the bracket and the chosen coordinate evaluations to the
Jacobian. The full-column test detects the normalized tangent basis. -/
def sliceSystem {R : Type*} [CommRing R] (M : Matrix I (Fin 17) R)
    (p : Fin 17) (s : Fin m → Fin 17) : Matrix (I ⊕ Option (Fin m)) (Fin 17) R
  | .inl i => M i
  | .inr none => Pi.single p 1
  | .inr (some j) => Pi.single (s j) 1

theorem sliceSystem_map {R S : Type*} [CommRing R] [CommRing S] (M : Matrix I (Fin 17) R)
    (p : Fin 17) (s : Fin m → Fin 17) (q : R →+* S) :
    (sliceSystem M p s).map q = sliceSystem (M.map q) p s := by
  ext i j
  rcases i with i | (_|i) <;> simp [sliceSystem,Pi.single_apply,apply_ite q]

theorem sliceSystem_zero (M : Matrix I (Fin 17) K) (p : Fin 17) (s : Fin m → Fin 17)
    (v : Fin 17 → K) :
    sliceSystem M p s *ᵥ v = 0 ↔ M *ᵥ v = 0 ∧ v p = 0 ∧ ∀ i, v (s i) = 0 := by
  have row (q : Fin 17) : (Pi.single q 1 : Fin 17 → K) ⬝ᵥ v = v q := by
    simp [dotProduct,Pi.single_apply]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),
      (row p).symm.trans (congrFun h (.inr none)),
      fun i => (row _).symm.trans (congrFun h (.inr (some i)))⟩
  · rintro ⟨a,b,c⟩
    funext i
    rcases i with i | (_|i)
    · exact congrFun a i
    · exact (row _).trans b
    · exact (row _).trans (c i)

theorem sliceSystem_injective (M : Matrix I (Fin 17) K) (p : Fin 17) (s : Fin m → Fin 17) :
    Function.Injective (sliceSystem M p s).mulVec ↔ SeparatesSlice M p s := by
  constructor
  · intro inj v a b c
    exact inj (((sliceSystem_zero M p s v).mpr ⟨a,b,c⟩).trans (mulVec_zero _).symm)
  · intro sep v w e
    have h : sliceSystem M p s *ᵥ (v-w) = 0 := by rw [mulVec_sub,e,sub_self]
    obtain ⟨a,b,c⟩ := (sliceSystem_zero M p s _).mp h
    exact sub_eq_zero.mp (sep _ a b c)

variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} {p : Fin 17}

/-- A local normalized point and its residue. The polynomial map need
only be specified once, before passing to either field. -/
structure RegularSlice (Z : Ideal P) (O : Subring K) (p : Fin 17) where
  ψ : P →+* O
  ρ : O →+* ℂ
  units : DetectsUnits ρ
  x : Fin 17 → ℂ
  residue : ρ.comp ψ = eval x
  point : OnSlice Z (O.subtype.comp ψ) p

variable (U : RegularSlice Z O p)
def RegularSlice.generic := O.subtype.comp U.ψ

theorem RegularSlice.closed : OnSlice Z (eval U.x) p := by
  rw [← U.residue]
  have zero (q : P) (h : q ∈ Z) : U.ψ q = 0 := Subtype.ext (U.point.hit h)
  have one : U.ψ (X p) = 1 := Subtype.ext U.point.one
  exact ⟨fun q h => RingHom.mem_ker.mpr (by simp [zero q h]),U.point.weight,
    by simp [one]⟩

/-- Choose axes on the residue tangent first. The same axes lift and
the differential of the inverse chart has regular entries. -/
theorem regular_tangent_frames (C : ConeDifferential Z B) :
    ∃ (T : TangentFrame C U.generic p) (V : TangentFrame C (eval U.x) p),
      T.s = V.s ∧ ∀ i j, T.H i j ∈ O := by
  obtain ⟨V⟩ := tangent_frame_exists C U.closed
  let M := (relationRows C.f).map U.ψ
  let A := sliceSystem M p V.s
  have closed : A.map U.ρ = sliceSystem (C.jac (eval U.x)) p V.s := by
    exact (sliceSystem_map M p V.s U.ρ).trans
      (congrArg (fun q => sliceSystem (C.jac q) p V.s) U.residue)
  have generic : A.map O.subtype = sliceSystem (C.jac U.generic) p V.s :=
    sliceSystem_map M p V.s O.subtype
  have inj : Function.Injective (A.map U.ρ).mulVec := by
    rw [closed,sliceSystem_injective]
    exact V.sep
  obtain ⟨lifted,reg⟩ := regular_full_columns A U.units inj
  rw [generic,sliceSystem_injective] at lifted
  rw [generic] at reg
  obtain ⟨H,tan,piv,dual⟩ := slice_lifts (slice_dimension C U.point) lifted
  refine ⟨⟨U.point,V.s,lifted,H,tan,piv,dual⟩,V,rfl,fun i j => reg (H.col j) ?_ i⟩
  intro k
  rcases k with k | (_|k)
  · change (C.jac (O.subtype.comp U.ψ) *ᵥ H.col j) k ∈ O
    rw [tan]; exact O.zero_mem
  · simp [mulVec,sliceSystem,dotProduct,Pi.single_apply,Matrix.col,piv]
    exact O.zero_mem
  · simp [mulVec,sliceSystem,dotProduct,Pi.single_apply,Matrix.col,dual]
    split
    · exact O.one_mem
    · exact O.zero_mem

end Ericksen.AppendixJ
