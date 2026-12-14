import AppendixJ.SpatialZero

namespace Ericksen.AppendixJ
open Matrix Module

/-- The infinitesimal generator of weighted dilation of the seventeen slots. -/
def jetEuler (x : Fin 17 → ℂ) (i : Fin 17) := (cylinderWeight i : ℂ)*x i

theorem jet_euler_nonzero {x : Fin 17 → ℂ} (nx : x ≠ 0) : jetEuler x ≠ 0 := by
  intro zero
  apply nx
  funext i
  have pos : 0 < cylinderWeight i := by fin_cases i <;> decide
  have nz : (cylinderWeight i : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  exact (mul_eq_zero.mp (congrFun zero i)).resolve_left nz

/-- Consequences of the scale-bundle step in J.1.10. The two input
conditions are kept separate from the pointwise linear algebra. -/
theorem two_spatial_generators {x : Fin 17 → ℂ} (nx : x ≠ 0)
    (F : Matrix (Fin 17) (Fin 3) ℂ) (low : F.rank ≤ 2)
    (lift : jetEuler x ∈ LinearMap.range F.mulVecLin) :
    ∃ v w : Fin 3 → ℂ, v ≠ 0 ∧ w ≠ 0 ∧ F.mulVecLin v = 0 ∧
      F.mulVecLin w = jetEuler x ∧ ∀ a b : ℂ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨w,hw⟩ := lift
  have dim := F.mulVecLin.finrank_range_add_finrank_ker
  change F.rank + _ = _ at dim
  simp only [Module.finrank_pi,Fintype.card_fin] at dim
  have pos : 0 < finrank ℂ (LinearMap.ker F.mulVecLin) := by omega
  haveI : Nontrivial (LinearMap.ker F.mulVecLin) := finrank_pos_iff.mp pos
  obtain ⟨v,nz⟩ := exists_ne (0 : LinearMap.ker F.mulVecLin)
  have nv : (v : Fin 3 → ℂ) ≠ 0 := fun eq => nz (Subtype.ext eq)
  have ne := jet_euler_nonzero nx
  have nw : w ≠ 0 := fun eq => ne (hw.symm.trans (eq ▸ map_zero F.mulVecLin))
  have hv : F.mulVecLin v = 0 := v.property
  refine ⟨v,w,nv,nw,hv,hw,?_⟩
  intro a b eq
  have mapped := congrArg F.mulVecLin eq
  simp only [map_add,map_smul,hv,hw,smul_zero,zero_add,map_zero] at mapped
  have bz := (smul_eq_zero.mp mapped).resolve_right ne
  simp only [bz,zero_smul,add_zero] at eq
  exact ⟨(smul_eq_zero.mp eq).resolve_right nv,bz⟩

/-- In rank two there is just one line of Killing directions. -/
theorem rank_two_kernel_line (F : Matrix (Fin 17) (Fin 3) ℂ) (rank : F.rank = 2) :
    finrank ℂ (LinearMap.ker F.mulVecLin) = 1 := by
  have d := F.mulVecLin.finrank_range_add_finrank_ker
  change F.rank + _ = _ at d
  simp only [Module.finrank_pi,Fintype.card_fin] at d
  omega

/-- In rank one each spatial field is a multiple of Euler. No choice
of a nonzero bracket chart is needed to recover the three rates. -/
theorem rank_one_rates {x : Fin 17 → ℂ} (nx : x ≠ 0) (F : Matrix (Fin 17) (Fin 3) ℂ)
    (rank : F.rank = 1) (lift : jetEuler x ∈ LinearMap.range F.mulVecLin) :
    ∃ k : Fin 3 → ℂ, k ≠ 0 ∧ ∀ j, F.col j = k j • jetEuler x := by
  let W := LinearMap.range F.mulVecLin
  let e : W := ⟨jetEuler x,lift⟩
  have nz : e ≠ 0 := fun eq => jet_euler_nonzero nx (congrArg Subtype.val eq)
  have span := (finrank_eq_one_iff_of_nonzero' (K := ℂ) e nz).mp rank
  have mem (j : Fin 3) : F.col j ∈ W :=
    ⟨Pi.single j 1,by rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]; rfl⟩
  choose k eq using fun j => span ⟨F.col j,mem j⟩
  have col (j : Fin 3) : F.col j = k j • jetEuler x :=
    congrArg Subtype.val (eq j).symm
  refine ⟨k,?_,col⟩
  intro zero
  have empty : F = 0 := by
    ext i j
    change F.col j i = 0
    rw [col,zero]; simp
  rw [empty,Matrix.rank_zero] at rank
  contradiction

/-- The six first derivative coordinates and two second derivative
coordinates of a stationary ray. The factor two is the weight of q. -/
theorem stationary_selected_slots {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (sel : SelectedDerivatives x F) (k : Fin 3 → ℂ) (col : ∀ j, F.col j = k j • jetEuler x) :
    x 9 = k 1*x 1 ∧ x 10 = k 2*x 0 ∧ x 11 = k 2*x 1 ∧ x 12 = k 2*x 5 ∧
    x 13 = k 2*x 6 ∧ x 14 = k 2*x 8 ∧ x 15 = 2*k 2*x 9 ∧ x 16 = 2*k 2*x 13 := by
  have term (i j) : F i j = k j*((cylinderWeight i : ℂ)*x i) := congrFun (col j) i
  obtain ⟨a,b,c,d,e,f,g,h⟩ := sel
  have wt (i : Fin 17) (hi : i.val < 9) : cylinderWeight i = 1 := by
    fin_cases i <;> first | rfl | simp at hi
  rw [term,wt 1 (by decide)] at a
  rw [term,wt 0 (by decide)] at b
  rw [term,wt 1 (by decide)] at c
  rw [term,wt 5 (by decide)] at d
  rw [term,wt 6 (by decide)] at e
  rw [term,wt 8 (by decide)] at f
  rw [term,show cylinderWeight 9 = 2 from rfl] at g
  rw [term,show cylinderWeight 13 = 2 from rfl] at h
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul] at a b c d e f g h
  exact ⟨a,b,c,d,e,f,by linear_combination g,by linear_combination h⟩

end Ericksen.AppendixJ
