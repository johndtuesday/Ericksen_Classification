import AppendixJ.FlagDivisor

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {h p v : Fin 3 → K} (C : ScaleFlag S A h)

/-- Compare a fixed determinant with a projected coordinate and the
two frame coefficients. Only the pivot determinant is locally a unit. -/
theorem flag_place_order (loc : ScalePlaces D S) (hp : A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1)
    (hv : A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0) {z : Fin 3 → K}
    (d : (flagColumns z p v).det ≠ 0) (x : X) (n : z ⬝ᵥ flagRow C x ≠ 0) :
    D.ord x (flagColumns z p v).det =
      D.ord x (z ⬝ᵥ flagRow C x) + D.ord x (S.σ x) + D.ord x (v (C.k x)) := by
  have r := flag_matrix_unit (C.pivot x)
  rw [loc.rings x] at r
  have e := congrArg (D.ord x) (flag_det_scale C hp ep hv ev x z)
  unfold flagRow at *
  rw [D.product x _ _ r.1 d,order_unit D x r.1 r.2.1 r.2.2,zero_add,
    D.product x _ _ (mul_ne_zero n (S.nz x)) (kernel_slot_nonzero C hv ev nv x),
    D.product x _ _ n (S.nz x)] at e
  exact e

/-- Construct the numerical data of (C1) and a meromorphic frame of
J from the actual coefficient flag. Neither a degree nor a choice of
kernel frame is part of the input. -/
theorem flag_curve_lines (loc : ScalePlaces D S) (top : ScaleTop S)
    (hp : A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0)
    (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0) :
    ∃ L : CurveLines D, L.scaleFrame = S.σ ∧ L.kernelFrame = (fun x => v (C.k x)) ∧
      ∃ z, FrameDegree D (fun x => z ⬝ᵥ flagRow C x) L.places L.j := by
  classical
  obtain ⟨xx,_⟩ := top 0 (fun x _ => (S.O x).zero_mem)
  let x₀ := xx 0
  have dim : 0 < m := (Nat.zero_le (C.l x₀).val).trans_lt (C.l x₀).isLt
  obtain ⟨z,d,reg⟩ := flag_section_exists C x₀ hp ep hv ev nv
  have nk := kernel_slot_nonzero C hv ev nv
  obtain ⟨B,bs⟩ := scale_support loc
  obtain ⟨V,vs⟩ := selector_support D v C.k nk
  obtain ⟨U,us,total⟩ := D.principal _ d
  let T := B ∪ V ∪ U
  have sb : B ⊆ T := fun _ e => Finset.mem_union_left _ (Finset.mem_union_left _ e)
  have sv : V ⊆ T := fun _ e => Finset.mem_union_left _ (Finset.mem_union_right _ e)
  have su : U ⊆ T := Finset.subset_union_right
  have ob (x) (n : x ∉ T) := bs x (fun e => n (sb e))
  have ov (x) (n : x ∉ T) := vs x (fun e => n (sv e))
  have pt (x) := flag_place_order C loc hp ep hv ev nv d x (reg x).1
  let l := ∑ x ∈ T, D.ord x (S.σ x)
  let j := ∑ x ∈ T, D.ord x (z ⬝ᵥ flagRow C x)
  let k := ∑ x ∈ T, D.ord x (v (C.k x))
  have j0 : 0 ≤ j := Finset.sum_nonneg (fun x _ => D.good x _ (reg x).1
    (by rw [← loc.rings x]; exact (reg x).2))
  have det : j+l+k = 0 := by
    have s := (Finset.sum_subset su (fun x _ n => us x n)).symm.trans total
    simp_rw [pt,Finset.sum_add_distrib] at s
    exact s
  let L : CurveLines D := ⟨S.σ,fun x => v (C.k x),T,l,j,k,-j,
    scale_positive_degree loc top dim T ob,j0,neg_add_cancel j,by omega,
    ⟨S.nz,ob,rfl⟩,⟨nk,ov,rfl⟩⟩
  refine ⟨L,rfl,rfl,z,fun x => (reg x).1,?_,rfl⟩
  intro x n
  change x ∉ T at n
  have e := pt x
  rw [us x (fun t => n (su t)),ob x n,ov x n,add_zero,add_zero] at e
  exact e.symm

end Ericksen.AppendixJ
