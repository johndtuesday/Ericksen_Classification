import AppendixJ.FlagExact
import AppendixJ.ScaleTransfer

namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K X : Type*} [Field K] {m : ℕ} {O : Subring K}
variable {A : Matrix (Fin m) (Fin 3) K} {h p : Fin 3 → K} {S : ScaleAtlas K X m}

theorem projection_rank_drop (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1) :
    A.rank < (spatialRows A h).rank := by
  have incl : ker (spatialRows A h).mulVecLin ≤ ker A.mulVecLin := fun v hv =>
    mem_ker.mpr ((spatial_rows_apply A h v).mp (mem_ker.mp hv)).1
  by_contra! ge
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := (spatialRows A h).mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at a
  change (spatialRows A h).rank + _ = _ at b
  have e := Submodule.eq_of_le_of_finrank_le incl (by omega)
  have n : p ∈ ker A.mulVecLin := mem_ker.mpr hor
  rw [← e] at n
  exact one_ne_zero (ver.symm.trans ((spatial_rows_apply A h p).mp (mem_ker.mp n)).2)

theorem local_projected_rank (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K)
    (x : X) : (localProjected S A x).rank = A.rank := by
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := (localProjected S A x).mulVecLin.finrank_range_add_finrank_ker
  have e : ker (localProjected S A x).mulVecLin = ker A.mulVecLin := by
    ext z
    exact projection_kernel_invariant S A x z
  rw [e] at b
  exact Nat.add_right_cancel (b.trans a.symm)

def TwoRowMinor (O : Subring K) (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) : Prop :=
  (∀ i j, A i j ∈ O) ∧ (∀ j, h j ∈ O) ∧ ∃ r : Fin 2 → Option (Fin m),
    ∃ c : Fin 2 → Fin 3, ScalePivot O ((spatialRows A h).submatrix r c)

theorem third_slot {i j : Fin 3} (d : i ≠ j) :
    ∃ k : Fin 3, (∀ n, n = i ∨ n = j ∨ n = k) ∧ i ≠ k ∧ j ≠ k := by
  revert i j
  decide

theorem pair_pivot {a b : Fin 3 → K} (ra : ∀ i, a i ∈ O) (rb : ∀ i, b i ∈ O)
    (i j : Fin 3) (nz : a i*b j - a j*b i ≠ 0)
    (unit : (a i*b j - a j*b i)⁻¹ ∈ O) : ∃ k, CurvePivot O a b i j k := by
  have d : i ≠ j := by rintro rfl; exact nz (sub_self _)
  obtain ⟨k,e,r,s⟩ := third_slot d
  exact ⟨k,e,⟨d,r,s⟩,ra,rb,nz,unit⟩

/-- A unit two-row minor must use the scale row when the horizontal
rank is at most one. Thus a chart for the flag is available locally. -/
theorem flag_pivot_of_minor (low : A.rank ≤ 1) (P : TwoRowMinor O A h) :
    ∃ l i j k, CurvePivot O (A l) h i j k := by
  obtain ⟨ra,rh,r,c,U⟩ := P
  have nz := U.nz
  have unit := U.regular
  rw [det_fin_two] at nz unit
  simp only [submatrix_apply] at nz unit
  cases h₀ : r 0 with
  | none =>
    cases h₁ : r 1 with
    | none =>
      simp [h₀,h₁,mul_comm] at nz
    | some l =>
      simp only [h₀,h₁,spatialRows] at nz unit
      rw [mul_comm (h _),mul_comm (h _)] at nz unit
      exact ⟨l,c 1,c 0,pair_pivot (ra l) rh _ _ nz unit⟩
  | some l =>
    cases h₁ : r 1 with
    | none =>
      simp only [h₀,h₁,spatialRows] at nz unit
      exact ⟨l,c 0,c 1,pair_pivot (ra l) rh _ _ nz unit⟩
    | some t =>
      have two : 2 ≤ A.rank := rank_ge_of_minor A ![l,t] c (by
        rw [det_fin_two]
        simp only [h₀,h₁,spatialRows] at nz
        exact nz)
      omega

/-- A local projected row of a pivot detects every horizontal motion. -/
theorem pivot_projected_zero (low : A.rank ≤ 1) {l : Fin m} {i j k : Fin 3}
    (P : CurvePivot O (A l) h i j k) (z : Fin 3 → K) :
    z ⬝ᵥ (A l) = 0 ↔ A *ᵥ z = 0 := by
  rw [dotProduct_comm]
  refine ⟨fun eq => ?_,fun e => congrFun e l⟩
  obtain ⟨t,nz⟩ : ∃ t, A l t ≠ 0 := by
    by_contra! all
    exact P.nz (by simp [all])
  exact pivot_detects_kernel A (fun _ => l) (fun _ => t) low
    (by rw [det_fin_one]; exact nz) z (fun _ => eq)

end Ericksen.AppendixJ
